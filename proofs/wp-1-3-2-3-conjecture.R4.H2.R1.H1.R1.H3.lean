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
def tree0 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,2,7,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,2,7,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,2,7,9],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,2,7,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,2,7,13],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,2,7,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,2,7,18],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,2,7,19],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,2,7,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,2,7,27],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,2,7,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,2,7,39],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,2,7,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,2,7,55],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,2,7,63],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,0,1,1,2,9],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,2,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,2,13],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,2,15],true⟩ [⟨[],[0]⟩],.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.split [.reserve,.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [0,0,1,1,2,7,5,15,0,0,0,0,0] [0,0,1,1,2,15,9,0,0,0,0,0,0] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,0,1,1,2,7,5],⟨[],[0]⟩⟩,[(12863,.height 7),(15993,.vote 3 4),(23269,.vote 4 5),(15657,.vote 5 6),(12408,.vote 6 7),(3882,.both 4 5),(7233,.both 5 6),(8695,.nested 6 7)],0x10000000e74643e810000000d0c8a9da10000000def1edf510000000c6fe5b4810000000a1c302b610000000950cc2e610000000639577801000000054fc432f100000006af73aea10000000596e5222100000006f27aa0a100000005ea8074c100000004a861adf1000000031f1f811100000002cb72ea2100000004a86b600100000002543bd951000000025430655100000000ee7eb00100000005eaf613610000000596d16e61000000036cb846a100000002cb691221000000025424f5f100000000ee758a2100000002cb70d00100000000ee7dfde100000000ee74d441000000000000000,0x4800000000000,4⟩,
  ⟨⟨[0,0,1,1,2,7,7],⟨[],[0]⟩⟩,[(11807,.height 7),(20459,.vote 3 4),(23565,.vote 4 5),(16747,.vote 5 6),(9238,.vote 6 7),(3564,.both 4 5),(6639,.both 5 6),(7981,.nested 6 7)],0x10000000c60392d010000000b15eabbc10000000cca41fe710000000b6a7ef8410000000863536a41000000088cfe7ce100000005b6806ae100000004e01f76d100000005b0bc18c1000000052166c3a10000000660a49cd1000000056e5024910000000446916bb100000002dd8b3af10000000290bb49e10000000446783c1100000002233c89d100000002234f766100000000daecec0100000005214acce100000002909fffa10000000223411db100000000dae171e10000000290a6774100000000dadd1be100000000daec3f81000000000000000,0x2200000000000,5⟩,
  ⟨⟨[0,0,1,1,2,7,9],⟨[],[0]⟩⟩,[(6692,.height 5),(6169,.height 6),(7214,.height 7),(45681,.vote 3 4),(24280,.vote 4 5),(9440,.vote 5 6),(523,.slope 6 7)],0x10000001326f6b10100000010e89d000100000011a80b59010000000f69b1a8010000000c6be99e010000000aecfe460100000009edb6b60100000007ef2b3f81000000092e410a01000000072fb593810000000839db1f0100000006baf71a0100000004e35aae0100000004ca6f49010000000397d1a20100000005fb97670100000003bd3a0c81000000023e4b0b01000000017edcb20100000006bb230c01000000053c37b40100000005fbad6001000000047cc20801000000023e610401000000017eeb5801000000017eeb5801000000000000000,0x8800040000,4⟩,
  ⟨⟨[0,0,1,1,2,7,11],⟨[],[0]⟩⟩,[(2450,.height 5),(9705,.height 6),(6451,.height 7),(44167,.vote 3 4),(23264,.vote 4 5),(10015,.vote 5 6),(213,.nested 3 4),(107,.successor 4),(3628,.both 5 6)],0x100000012de92040100000010ced54ec100000010fb1200010000000ee3b43b010000000c9d0511410000000aa2a1de0100000009ddb717e100000007cc775be10000000919088fa1000000071707f62100000007c376d48100000006619eb94100000004ba0f334100000004b9f577c1000000038b7df4e100000005ac2d7ec1000000038b9044610000000220912e01000000016b01b00100000004f6771141000000044104ae810000000220750a41000000016afcad81000000016b0b5381000000000000000,0x32000200000,5⟩,
  ⟨⟨[0,0,1,1,2,7,13],⟨[],[0]⟩⟩,[(1395,.height 6),(8701,.height 7),(35836,.vote 3 4),(22836,.vote 4 5),(16573,.vote 5 6),(5835,.vote 6 7),(190,.successor 4),(3470,.both 5 6),(5165,.both 6 7)],0x10000000bc05249210000000aa4e893210000000afc4d92a100000009d997db41000000085856bf21000000077e6e0481000000067424bb010000000560070661000000060bc4eb2100000004fef337e100000004531c2a81000000039af97e8100000002ea201971000000031a9b97a1000000027f7de0210000000354aa9c710000000214e9e351000000013fcb639100000000d52e9f210000000321a1be31000000027f675a8100000000d520a1e100000000d52616c1000000000000000,0x9000060020000000000,5⟩,
  ⟨⟨[0,0,1,1,2,7,15],⟨[],[0]⟩⟩,[(1639,.height 6),(8716,.height 7),(33060,.vote 3 4),(25354,.vote 4 5),(17106,.vote 5 6),(5664,.vote 6 7),(3488,.both 5 6),(4972,.both 6 7)],0x10000000c123840010000000ae9f5f7010000000b55cb88010000000a26338d01000000089971650100000007c703970100000006d4e6890100000005b3f9f2010000000648ecd30100000005443f1581000000046f761d8100000003aafeb48100000002f85191410000000354c9fc0100000002ac916c810000000363710dc10000000231bf8e61000000014bce33c100000000eb24e7810000000282d05f0100000000d6479d8100000000d6412401000000000000000,0x400000000,5⟩,
  ⟨⟨[0,0,1,1,2,7,18],⟨[],[0]⟩⟩,[(18554,.height 6),(26561,.height 7),(1670,.vote 3 4),(27924,.vote 4 5),(17284,.both 4 5),(8007,.successor 5)],0x10000002386e040110000001ea0789e5100000022767129410000001c869c034100000019eb7fb20100000016cf41a56100000013b2f107d100000011f89772010000000fe5be3d010000000dd2eb6c410000001c914dcd01000000175e8a492100000012a98a35c10000000dd2e508010000000a5e2bc6010000000e83e7518100000006388624810000000a5e329f210000000425ab1c0100000011dfb18c810000000e02b4b1c10000000a5e329f21000000063880aa010000000425ab1c010000000425b09681000000000000000,0x8042000,5⟩,
  ⟨⟨[0,0,1,1,2,7,19],⟨[],[0]⟩⟩,[(18327,.height 6),(26235,.height 7),(2236,.vote 3 4),(28221,.vote 4 5),(17072,.both 4 5),(7909,.successor 5)],0x100000023412bae810000001e6a243781000000221b12bf010000001c3dddaa01000000199a24f0010000001687a9c701000000137523c8a100000011c036b1010000000fb3dce2010000000da78bba010000001d24c08c810000001747914481000000126ef412010000000da78313010000000a3da079810000000e56503c010000000624fa80010000000a3d9caa8100000004189f44010000000de78d6e010000000a3daefa01000000062504df010000000418adea010000000418aade01000000000000000,0x8042000,5⟩,
  ⟨⟨[0,0,1,1,2,7,23],⟨[],[0]⟩⟩,[(17344,.height 6),(24828,.height 7),(4508,.vote 3 4),(29680,.vote 4 5),(16156,.both 4 5),(7484,.successor 5)],0x100000021c3d011210000001d2f3c5fe1000000208b1f88c10000001afe7420c1000000183a988d010000001552426aa1000000128909f8f1000000110ea80c810000000edc4d09010000000cec11dfc10000001cb3e5ffe1000000172736aea10000001171e584410000000d9182c00100000009b11440010000000d916b488100000005d09ded8100000009b10a78e100000003e06e800100000009b10a78e100000003e06e800100000003e066ad81000000000000000,0x30084000,5⟩,
  ⟨⟨[0,0,1,1,2,7,27],⟨[],[0]⟩⟩,[(9769,.height 6),(19635,.height 7),(6948,.vote 3 4),(58716,.vote 4 5),(4933,.slope 6 7)],0x100000018a569f601000000155c28a201000000155c28a2010000001212e74e010000001186b1c0010000000df755a5010000000f513b73010000000c07fa1f010000000d523723010000000a08f5cf01000000115008d4810000000e06c780810000000a08f5cf0100000008beb8cb0100000006d64d6481000000083723520100000004ede1fe0100000004ede1fe01000000034941540100000004ede1fe010000000349415401000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,0,1,1,2,7,31],⟨[],[0]⟩⟩,[(9815,.height 6),(19816,.height 7),(7230,.vote 3 4),(58139,.vote 4 5),(5000,.slope 6 7)],0x100000018d631c101000000158671d401000000158671d4010000001236b1e70100000011a96125010000000e12fc808100000010c070e1a10000000d74008d010000000d6b2c4c010000000a1b6c5f0100000011bbf966010000000e6c3979010000000a1b6c5f010000000a317f018100000006e1bf1481000000084772200100000004f7aae00100000004f7aae001000000034fc74001000000034fb89a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,2,7,39],⟨[],[0]⟩⟩,[(42221,.height 7),(1386,.vote 4 5),(15241,.vote 5 6),(14549,.both 4 5),(26603,.wait 5 6 5)],0x100000020a941be410000001bcc7ae2710000001c9ab5d2d10000001826b083610000001a0da53c710000001667dadd6100000013a18cddb100000010efd5d26100000011e2b737b10000000f31002c6100000014304e121100000010efd087210000000f30fae12100000009f474c90100000008359f230100000018dc6fd941000000102904c6310000001028fe2821000000096fe7ae0100000008f5bac861000000037db5bd61000000037db07221000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,2,7,47],⟨[],[0]⟩⟩,[(39706,.height 7),(16644,.vote 4 5),(24687,.vote 5 6),(18963,.wait 5 6 5)],0x10000002349c810610000001e8f9245810000001f56e2cce10000001aee9de6910000001c3e1c0081000000189d27a19100000018e74454a100000014aa28b4410000001695ce0fa10000001258b26f4100000010bc272a010000000e6ab0e5010000000c73a6d1810000000b64623d010000000912ebf80100000018e71f1b2100000010e38efb910000000d4ffe4a0100000008dffedc0100000004a2d9ed41000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,2,7,55],⟨[],[0]⟩⟩,[(30941,.height 7),(13920,.vote 3 4),(55073,.vote 4 5),(66,.both 4 5)],0x100000020cc2431a10000001d645181210000001d33abeaa100000019be7143a1000000182e7b06b100000014bb8e5c9100000014b7b198210000001144e5a7e10000001143bea9710000000dd08af01100000011580eb3210000000de1142dc10000000a69d299210000000dd4ea9c010000000a5faff501000000114733a4c10000000a5c30384100000006f291048100000006ea754e0100000000040ddb41000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,2,7,63],⟨[],[0]⟩⟩,[(46752,.height 7),(53248,.vote 4 5)],0x10000002f0644e00100000029ccaf000100000029ccaf0001000000249319200100000024931920010000001f598340010000001f598340010000001a1fed60010000001a1fed600100000014e65780010000001f598340010000001a1fed600100000014e657800100000014e65780010000000facc1a0010000001a1fed60010000000facc1a0010000000facc1a0010000000a732bc001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,2,9],⟨[],[0]⟩⟩,[(11871,.height 5),(26330,.height 6),(38653,.vote 3 4),(12734,.nested 3 4),(6367,.successor 4),(4046,.slope 5 6)],0x10000001aaee0d581000000184fb1618100000015d2234501000000139150a4c10000000dbfb75d010000000b1aff9e01000000114e87b2c10000000ee126d2810000000a30f02f0100000007c38d7a010000000de00f64810000000c73c0740100000005562ac50100000008e4fb1ac1000000038ec72e010000000bdbf8408100000008e4fb1ac100000005562ac501000000038ec72e01000000038ece8101000000000000000,0xc092000,5⟩,
  ⟨⟨[0,0,1,1,2,11],⟨[],[0]⟩⟩,[(11308,.height 5),(27007,.height 6),(37871,.vote 3 4),(12772,.nested 3 4),(6386,.successor 4),(4657,.slope 5 6)],0x10000001ac32d5e01000000186237d00100000015e2c0330100000013a036bb010000000ea8e6ad010000000b06ea040100000013a9be9c610000000ec1ae2e810000000b30243701000000079ea53c010000000dea930b010000000c7d317201000000055a337c0100000008ebbd7381000000039177a80100000008ebcfc3010000000391864e010000000391864e01000000000000000,0xc08800,5⟩,
  ⟨⟨[0,0,1,1,2,13],⟨[],[0]⟩⟩,[(3441,.height 5),(18407,.height 6),(5775,.vote 2 3),(64894,.vote 3 4),(7483,.slope 5 6)],0x10000000ea67530010000000d6deb6c010000000c3561a8010000000a6093020100000006ce643f010000000595da7b0100000008be1056010000000595da7b01000000045d50b7010000000324c6f30100000007533a9801000000061ab0d40100000003a99d4c0100000003a99d4c01000000027113880100000003a99d4c010000000271138801000000000000000,0x702880000000000,6⟩,
  ⟨⟨[0,0,1,1,2,15],⟨[],[0]⟩⟩,[(4247,.height 5),(19828,.height 6),(68134,.vote 3 4),(7790,.slope 5 6)],0x10000001024d55f010000000e5999e5010000000d74037b010000000b6f69b98100000009198f30010000000668c49f0100000009198f30010000000668c49f010000000668c49f0100000003b7fa0e01000000081275ac0100000006ba0cba0100000004093ad60100000004093ad60100000002b0d1e40100000002b0c33e01000000000000000,0x60020000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [0,0,1,1,2,7,5,15,0,0,0,0,0] [0,0,1,1,2,15,9,0,0,0,0,0,0] 12 .minima := by
  have v := (Vetted.join (Vetted.all validated1) (Vetted.all validated2))
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .split [.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [0,0,1,1,2,7,5,15,0,0,0,0,0] [0,0,1,1,2,15,9,0,0,0,0,0,0] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [0,0,1,1,2,7,5,15,0,0,0,0,0] [0,0,1,1,2,15,9,0,0,0,0,0,0] 10 .one := by
  have v := Vetted.nil
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .split [.split [.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,2,7,5,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,5,18],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,5,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,5,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,5,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,5,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,5,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,5,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,5,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,5,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,5,69],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,5,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,5,77],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,5,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,5,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,5,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,5,103],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,5,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,5,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,5,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,2,7,7,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,7,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,7,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,7,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,7,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,7,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,7,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,7,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,7,18],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,7,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,7,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,7,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,7,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,7,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,7,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,7,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,7,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,7,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,7,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,7,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,7,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,7,103],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,7,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,7,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,7,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,2,7,9,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,9,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,9,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,9,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,9,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,9,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,9,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,9,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,9,18],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,9,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,9,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,9,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,9,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,9,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,9,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,9,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,9,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,9,73],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,9,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,9,77],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,9,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,9,91],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,9,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,9,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,9,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,2,7,11,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,11,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,11,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,11,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,11,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,11,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,11,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,11,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,11,18],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,11,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,11,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,11,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,11,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,11,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,11,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,11,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,11,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,11,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,11,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,11,91],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,11,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,11,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,11,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,2,7,13,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,13,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,13,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,13,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,13,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,13,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,13,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,13,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,13,18],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,13,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,13,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,13,27],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,1,2,7,13,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,1,2,7,13,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,13,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,13,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,13,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,13,77],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,13,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,13,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,13,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,13,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,2,7,15,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,15,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,15,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,15,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,15,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,15,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,15,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,15,15],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,1,2,7,15,18],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,15,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,15,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,1,2,7,15,27],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[]⟩],.leaf ⟨[0,0,1,1,2,7,15,31],false⟩ [⟨[0,1],[5]⟩,⟨[0,1,5],[]⟩],.leaf ⟨[0,0,1,1,2,7,15,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,15,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,15,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,15,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,15,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,15,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,15,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,15,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,2,7,18],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,27],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,2,7,31,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,31,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,31,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,31,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,31,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,31,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,31,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,31,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,31,18],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,31,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,31,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,31,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,31,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,31,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,31,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,31,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,31,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,31,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,31,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,2,7,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,7,63],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,2,9,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,9,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,9,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,9,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,9,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,9,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,9,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,9,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,9,18],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,9,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,9,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,9,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,9,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,9,41],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,9,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,9,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,9,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,9,59],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,9,63],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,2,11,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,11,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,11,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,11,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,11,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,11,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,11,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,11,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,11,18],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,11,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,11,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,11,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,11,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,11,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,11,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,11,59],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,11,63],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,2,13,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,13,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,13,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,13,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,13,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,13,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,13,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,13,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,13,18],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,13,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,13,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,13,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,13,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,13,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,13,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,13,63],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,2,15,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,15,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,15,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,15,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,15,9],false⟩ [⟨[0,1],[]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.split [.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,2,7,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,7,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,7,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,7,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,7,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,7,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,7,18],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,7,19],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,7,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,7,27],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,7,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,7,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,7,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,7,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,7,63],true⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,1,2,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,15],true⟩ [⟨[0],[1]⟩],.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [0,0,1,1,2,7,5,15,0,0,0,0,0] [0,0,1,1,2,15,9,0,0,0,0,0,0] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,0,1,1,2,7,5,15],⟨[0,1],[]⟩⟩,[(4198,.height 7),(20332,.vote 2 3),(24089,.vote 3 4),(19367,.vote 4 5),(17648,.vote 5 6),(10096,.vote 6 7),(839,.both 4 5),(1342,.nested 5 6),(2089,.both 6 7)],0x100000005bbdb72f10000000541fcb84100000004c55da741000000044e3f42e100000003d4fe0561000000035ea69c1100000003b92bd1a1000000033afeca8100000002f5c7b1710000000295ada47100000002455518f1000000026ae926b1000000021ef52d810000000219febbc100000001c47dd91100000001659dfbf1000000013674ebe1000000025591968100000001ee87691100000001c76e6a41000000016305267100000001305ca95100000000e236e9c1000000013a404bc100000000e240118100000000b968e751000000008176b2a10000000135240001000000009a9115a10000000080d51a8100000000338786a1000000009a8d6c2100000000338208610000000033895b61000000000000000,0xb80a30e060080e120708102010d732034031d50820c0420000000034008180440001de002100030164807076ebac0760065ce660c060aa09800000000ec00001806020301010020004000000000000000000000000000000000000000000,10⟩,
  ⟨⟨[0,0,1,1,2,7,5,18],⟨[0,1],[]⟩⟩,[(3340,.height 6),(3177,.height 7),(24280,.vote 2 3),(27651,.vote 3 4),(18949,.vote 4 5),(14318,.vote 5 6),(4791,.vote 6 7),(1729,.both 3 4),(280,.successor 4),(1484,.nested 5 6)],0x1000000086cfa252100000007aa836e210000000687b3e47100000006170ae8e1000000057bc125c10000000500f11da100000004f64be8d1000000046e57d1a100000006497349a100000005692d5571000000045720838100000003d7ad4a01000000032fd96c010000000265c39e11000000019161da4100000002a7ed8d0100000001b5bc8c0100000003407342710000000304e406e100000002193ec6d100000001c6646fa100000002372d1a710000000153e3b8010000000191630be100000000bd084ea10000000153f7858100000000a5c48601000000035f7eeea100000002d21b3d710000000212f0ae8100000001937d7501000000013e8bda010000000109823e01000000006a33800100000001096fee81000000006a24da01000000006a34b1a1000000000000000,0x44ea0202d65c001a60880d3208064000c0000010020009900006000191a090300d320640206a812082400e000000000000000400000000000000,9⟩,
  ⟨⟨[0,0,1,1,2,7,5,19],⟨[0,1],[]⟩⟩,[(3229,.height 6),(3129,.height 7),(24113,.vote 2 3),(27529,.vote 3 4),(18961,.vote 4 5),(14565,.vote 5 6),(5156,.vote 6 7),(1671,.both 3 4),(213,.successor 4),(1435,.nested 5 6)],0x10000000839130f61000000077d139e61000000066a8fe3d100000005f70689a10000000565dfd30100000004eccec1d100000004e332e5f1000000045c72546100000006318510d100000005556a858100000004493a895100000003ce0e8541000000032882c2810000000254a7efa100000001875dfec100000002a1c2073100000001b45cfc01000000032ecdc31100000002ee980ee1000000020e18113100000001baab25a1000000022e34acd10000000150de192100000001875b562100000000ba120f610000000150df5a3100000000a6dad80100000002b9ff258100000002013c955100000001861091410000000133f23a8100000001009eeb310000000066a74c0100000001009a57510000000066a3a2810000000066a4a361000000000000000,0x44ea0202d65c000d3044069904064000c000001002000320000c0003234190300d32064048606a8120412001c0000000000000002000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,0,1,1,2,7,5,23],⟨[0,1],[]⟩⟩,[(1314,.height 6),(3741,.height 7),(22756,.vote 2 3),(26589,.vote 3 4),(18823,.vote 4 5),(16657,.vote 5 6),(6564,.vote 6 7),(1307,.both 3 4),(1122,.nested 5 6),(1127,.both 6 7)],0x100000006ae458d01000000061da5a001000000055ec8e7a100000004f1676241000000048711ea51000000041f70a9e100000004233f936100000003b05edc210000000534be0441000000048178ef3100000003ad4d92d100000003437b200100000002bf9f09e100000001de7d3271000000013df04bd1000000024a6843810000000184d78221000000029c2a02810000000256e3d4d100000001b0d75da1000000016611fe1100000001d84652610000000125350e71000000013e025051000000009d70e89100000001253f6491000000009a506961000000019134220100000000f0adcdc100000000c89f3c11000000005036af6100000000c8ab6b910000000050406f01000000005048b3e1000000000000000,0x20002a91c2000699042034cc19204324000c40080000180009000000001801034320d3206034660d320c8060d3308c804324003800000000000008008000010000000000000000000000,10⟩,
  ⟨⟨[0,0,1,1,2,7,5,27],⟨[0,1],[]⟩⟩,[(4478,.height 7),(1537,.vote 1 2),(22474,.vote 2 3),(25133,.vote 3 4),(19716,.vote 4 5),(16871,.vote 5 6),(5649,.vote 6 7),(1338,.nested 5 6),(2805,.both 6 7)],0x100000006207385e100000005a055abe1000000052fafc97100000004a019f7e10000000458a8262100000003d88a4c2100000004108426510000000380ee54c10000000364e5c4c100000002e4c7eac1000000027422085100000002d84e98210000000261c2b1a1000000019cc322b10000000154f665310000000154f665310000000136cb066100000002a3e4921100000002442d659100000001e47639110000000184bf0c910000000146ebd24100000000fe08f96100000000f5391b1100000000957e451100000000957e4511000000006b86de21000000015ff68eb1000000011f2e1741000000005fbd4a21000000005fb38301000000000000000,0xc986080001cc0e7000000010040180000008803001a98481939208080000000000000000200000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,2,7,5,31],⟨[0,1],[]⟩⟩,[(4066,.height 7),(1832,.vote 1 2),(22041,.vote 2 3),(24832,.vote 3 4),(19175,.vote 4 5),(17753,.vote 5 6),(7170,.vote 6 7),(1011,.nested 5 6),(2120,.both 6 7)],0x1000000059eec1c81000000052a97d68100000004c1f405410000000441ef4a81000000040307c041000000038eb37a4100000003c1ea8fc10000000341e5d501000000034037184100000002cbe2d24100000002633f010100000002a60aee410000000241dc5f8100000001acfa62410000000163358b810000000163358b810000000138e865010000000273c2b0810000000217edc74100000001bc18de01000000016043f4c1000000013e8e5dc100000000f0b96d61000000011ad5e88100000000ab7c0c8100000000ab7c0c81000000007844610100000000d90f3c8100000000485fa30100000000484ff681000000000000000,0xc9840c0000039c0727000020000000180200c0000004401c0064e10419392404820000000000000000001000000000000000000000000000000,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,0,1,1,2,7,5,39],⟨[0,1],[]⟩⟩,[(1565,.height 6),(3573,.height 7),(25837,.vote 2 3),(22687,.vote 3 4),(19984,.vote 4 5),(16187,.vote 5 6),(5483,.vote 6 7),(1458,.both 3 4),(2716,.both 4 5),(509,.successor 5)],0x100000006b4a2c001000000061beccf4100000004f05f25e100000004de3d634100000003e0fcb32100000003807a908100000003c43db4a1000000037801b3c1000000046ca1ce110000000400b0b8b1000000034a48cc71000000029c5a55c1000000026b55358100000003b84171a100000002962b2df1000000029632071100000001b8326e010000000256694ee100000002710df3410000000183d4aba100000001645f11c10000000163bcf7a100000000b13f6181000000022af2ca71000000014b13a871000000014b1a819100000000af52d00100000001bfbb47f100000000dfdc25f100000000dfe2ff1100000000598cce01000000010ca29ec1000000005989b6c100000000598f3141000000000000000,0x813000006004c00080000000000000000038043840127000080000000000000008000000000000000,8⟩,
  ⟨⟨[0,0,1,1,2,7,5,47],⟨[0,1],[]⟩⟩,[(1880,.height 6),(3036,.height 7),(24345,.vote 2 3),(27682,.vote 3 4),(22060,.vote 4 5),(15110,.vote 5 6),(3668,.vote 6 7),(1752,.both 4 5),(467,.successor 5)],0x1000000069f36df81000000060ee1dc01000000053cad890100000004ee37d501000000045bd0840100000003d2d9cf81000000042361d10100000003ab76ad01000000035635878100000002fbafb38100000002b235700100000002b22fc8810000000268b585010000000342aae5c1000000027c7d61c100000001db12a701000000019192bc01000000027c18000100000002636bd40100000001ce5f5801000000018c3dbc0100000000f4b387c100000000b50fa40100000001e98bae81000000013e45c24100000000dc7fc1010000000092ffd601000000010cfdcac1000000006b931001000000006b9e5f01000000000000000,0x900001c014e0004000000000000000302a83c009380020000000000000000400000000000000,9⟩,
  ⟨⟨[0,0,1,1,2,7,5,55],⟨[0,1],[]⟩⟩,[(1561,.height 6),(2907,.height 7),(333,.vote 1 2),(24290,.vote 2 3),(20193,.vote 3 4),(20987,.vote 4 5),(20838,.vote 5 6),(7339,.vote 6 7),(100,.both 1 2),(1454,.both 3 4)],0x100000005e77ac501000000056ab86a4100000004bd7977210000000464217241000000041945778100000003be2c189100000003b18e45e100000003583d4cc100000005229ac5f1000000047f4dbc910000000395226b71000000032030e08100000002a5a9720100000002119abdd1000000015f010081000000027f24a5f100000001a6003a0100000002320501210000000205561741000000017f6c05e10000000152c427c100000001b6ed492100000000f9828301000000015eff154100000000ac6d25c1000000013f911ff100000000a657020100000000df4b20f100000000595236010000000059504ac1000000000000000,0x308024000012400800000000000000000012089102230000800000000000000000080000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,0,1,1,2,7,5,63],⟨[0,1],[]⟩⟩,[(2033,.height 6),(2033,.height 7),(3026,.vote 1 2),(23152,.vote 2 3),(24243,.vote 3 4),(20066,.vote 4 5),(19782,.vote 5 6),(5665,.vote 6 7)],0x10000000573f3480100000004ff9f0201000000048b4abc010000000416f676010000000416f6760100000003a2a2300100000003a2a23001000000032e4dea010000000368780d0100000002f423c701000000027fcf810100000002b9f9a4010000000245a55e0100000001ee662981000000019726f501000000019726f501000000015cfcd20100000001d1511801000000019726f501000000015cfcd2010000000122d2af0100000000e8a88c0100000000ae7e69010000000122d2af0100000000ae7e690100000000ae7e690100000000745446010000000074544601000000000000000,0xc40120000049082480200000000000000000012048c4129801000000000000000020000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,2,7,5,69],⟨[0,1],[]⟩⟩,[(32106,.height 7),(3683,.vote 5 6),(8026,.successor 2),(13377,.gap 3 6),(13377,.gap 4 6),(10702,.nested 5 6),(18728,.successor 6)],0x1000000176c40488100000015876e838100000019d3c86cb1000000153adee7810000001289fe5d810000000f8c86e48100000011caa07f410000000e340d77c100000010bebe01810000000f8c86e4810000000e340d77c1000000099197f28100000008abf41b01000000107214c30100000009f790af0100000009f790af01000000047c3e32010000001a29c3fda100000014ee377dc100000011911b9cf10000000d7499a0810000000d7499a0810000000779b3d6410000000d748ea4010000000779aaae810000000779aaae8100000002fd7ecc01000000119101fa710000000d7483a7810000000a771556410000000779a186c10000000779a186c100000002fd7779010000000779985f0100000002fd70260100000002fd702601000000000000000,0x80000,4⟩,
  ⟨⟨[0,0,1,1,2,7,5,71],⟨[0,1],[]⟩⟩,[(31896,.height 7),(4313,.vote 5 6),(7974,.successor 2),(13290,.gap 3 6),(13290,.gap 4 6),(10632,.nested 5 6),(18606,.successor 6)],0x10000001744ef960100000015634fb00100000019a878ee41000000151743ea01000000126ad9f4010000000f7264380100000011acbc85010000000e1c2f3d0100000010a29350010000000f726438010000000e1c2f3d01000000098178c001000000089d556e010000001056878a0100000009e6ddc80100000009e6ddc8010000000474b09a010000001a7017d60100000014cb38240100000011d2c268010000000d5e11ce010000000d5e11ce01000000076d2656010000000d5e11ce01000000076d265601000000076d26560100000002f875bc010000000d5e11ce01000000076d265601000000076d26560100000002f875bc01000000076d26560100000002f875bc0100000002f875bc01000000000000000,0x100000,4⟩,
  ⟨⟨[0,0,1,1,2,7,5,77],⟨[0,1],[]⟩⟩,[(31823,.height 7),(7122,.vote 5 6),(14972,.both 4 5),(389,.gap 4 6),(30333,.nested 5 6),(15361,.successor 6)],0x100000018c3abe10100000016ecb097010000001e12080d610000001832187d210000001884b009410000001515b54d010000001c3b0cc361000000165b1d33210000001167c6e5810000000f90cb9b810000001069bce7010000000db9d051810000000e92c19d010000000eb7d223810000000c43d45541000000075bed28010000000584f1de010000001c3b0cc361000000165b1d3321000000188f2dadc100000013199d39c10000000e92c19d010000000b5143aec10000000c43d455410000000932de3a610000000584f1de0100000003adf694010000000f5a2dbd610000000b51397721000000055fd92b0100000003adee6781000000000000000,0x44000000,4⟩,
  ⟨⟨[0,0,1,1,2,7,5,79],⟨[0,1],[]⟩⟩,[(28880,.height 7),(15143,.vote 5 6),(2292,.nested 0 1),(2864,.successor 2),(13260,.both 4 5),(2125,.gap 4 6),(22916,.nested 5 6),(12520,.successor 6)],0x10000001772b8c0c1000000159e928fc1000000195b3676c10000001523b2a74100000016b7b1878100000013ca860141000000178729e841000000134fa618c100000010227d97410000000e4e660c410000000dfc79f4010000000c7a597dc10000000c286d65810000000ea05b14010000000c3052774100000007502e9081000000057c22020100000018a61fd241000000141ca41fc100000014fdfc8701000000107480d4810000000c30638e41000000092449f3e10000000c30638e41000000092449f3e1000000057c30a80100000003a8207001000000092442cfc100000003a81ab98100000003a81ab981000000000000000,0x1100000000,4⟩,
  ⟨⟨[0,0,1,1,2,7,5,87],⟨[0,1],[]⟩⟩,[(34102,.height 7),(15643,.vote 5 6),(1795,.successor 2),(17948,.gap 3 6),(14359,.nested 5 6),(16153,.successor 6)],0x10000001b7b1746c100000017dec7bdc10000001caf195fc10000001791aa39a100000012c15451e10000000fd8bcc7c100000013750154410000000fa558a701000000197994894100000015dd4500410000001590277c210000000dd73a0a410000000da3d5e981000000100c039c810000000806074c810000000d5f58f4010000000604848f010000001b6a1025410000001610af89a10000001162857f010000000d5f7a85c1000000120d9e27c10000000a079b6f210000000d5f6a0b0100000006049335010000000a078db38100000004030cce010000000a07891fa100000004030924810000000402fe2801000000000000000,0x90000000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,0,1,1,2,7,5,95],⟨[0,1],[]⟩⟩,[(29048,.height 7),(6855,.vote 4 5),(39199,.vote 5 6),(16599,.nested 5 6),(8299,.successor 6)],0x10000001b96bdad11000000189297d8810000001bce257bc1000000172aea35810000001a3da568410000001640f94b01000000197c86ee4100000014d94ba80100000017a6e78ac10000001467d5a2c1000000128ced19010000001216371541000000103b4e8b810000000b98151a010000000946768c810000000946768c8100000006f4d7ff0100000018de1f651100000013fe1752c100000014dceb64010000001039a8cac10000000f758945c10000000b98267f21000000094688dc0100000006f4e6a50100000006f4e6a50100000004a3446e0100000004a340c481000000000000000,0x4840000000000,4⟩,
  ⟨⟨[0,0,1,1,2,7,5,103],⟨[0,1],[]⟩⟩,[(27349,.height 7),(7004,.vote 5 6),(9844,.successor 2),(12687,.gap 3 6),(11819,.both 4 5),(16636,.nested 5 6),(14661,.successor 6)],0x10000001510955cc100000013d9ca43c100000015b7e1fb61000000126edca7a100000010d2230ae10000000e2dde42d10000000e8005c1510000000c0d70eb310000000ed08190f10000000e2dd40ef10000000c0d642a510000000881ea9af10000000716f557e10000000f98d612d10000000973f37dd10000000973e430010000000440f66a01000000179ae2e6c1000000130108f0410000000f9178ad210000000c0538e8010000000c05299a310000000674567be10000000cc2f28bd1000000071702e1510000000716f6208100000002d60360010000000716f091d100000002d5feede100000002d5f4ba01000000000000000,0x200000,4⟩,
  ⟨⟨[0,0,1,1,2,7,5,111],⟨[0,1],[]⟩⟩,[(22389,.height 7),(29901,.vote 5 6),(4959,.nested 0 1),(6198,.successor 2),(13787,.both 4 5),(15177,.nested 5 6),(7589,.successor 6)],0x100000013d95eef110000001231da86110000001175eaa5710000000fb6c0529100000012838a4ea1000000108a686c910000000fce788bf10000000e0f4e39110000000d3b9526b10000000b941bba3100000009ecb1a4e100000009eca9a0b100000008453f8b610000000d3b9981610000000b06f8e8d1000000069dcc0f8100000004f659f60100000012235c65910000000fa31f7ca10000000f151a3fa10000000ca4a3bdc100000008590318310000000658ec63610000000b06e7d1d100000008452e7ed100000004f64b5001000000034edce001000000034ee1ebe1000000000000000,0x40000000000000,5⟩,
  ⟨⟨[0,0,1,1,2,7,5,119],⟨[0,1],[]⟩⟩,[(28414,.height 7),(7957,.vote 4 5),(24097,.vote 5 6),(6177,.successor 2),(17295,.gap 3 6),(4942,.nested 5 6),(11118,.successor 6)],0x100000018a2fb67010000001626c6c001000000169889acc1000000144ba573010000001087d3e6810000000e6b76a6010000000edd40e5c10000000cee6cdf4100000015d0759501000000135440ee01000000106dfb91410000000b98fbd08100000009aa2077010000000f768de48100000007bb4c70810000000ce2cc300100000005cc786a010000001687123d410000001343f469f10000000d6a476a410000000acab25dc10000000e7f41c981000000072e01c9010000000ce2dd470100000005cc87100100000009aa24208100000003ddaf600100000003dda0ba01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,2,7,5,127],⟨[0,1],[]⟩⟩,[(23607,.height 7),(4883,.vote 3 4),(11862,.vote 4 5),(59648,.vote 5 6)],0x100000019c994e201000000174024c78100000017b571292100000015466de38100000016b276840100000013cb2fb5010000001474dfa60100000011d178d101000000151b36a8010000001277cfd3010000000fd468fe010000000fd468fe010000000d310229010000000e029066810000000a8d9b54010000000a8d9b540100000007ea347f01000000126ea37f210000000fffa039810000000f2e11fc010000000c8aab27010000000a8d9b540100000007ea347f010000000b5f29918100000007ea347f0100000007ea347f010000000546cdaa01000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,0,1,1,2,7,7,2],⟨[0,1],[]⟩⟩,[(9408,.height 7),(45349,.vote 0 1),(2343,.vote 2 3),(5771,.vote 4 5),(9649,.vote 5 6),(7893,.vote 6 7),(2526,.both 3 4),(4706,.both 4 5),(5658,.nested 5 6),(6696,.nested 6 7)],0x100000009a2fb774100000008976c6b110000000842b0fb4100000007e15d389100000006b4f49921000000062f2945210000000663445b61000000060fd68481000000070a731341000000061112b3a100000005270cbbc100000004272ad52100000003a31d1a41000000048bcbed210000000307e09c010000000307e29af100000001d18bb001000000048bdd1be10000000307eeeda100000002ba52ac810000000183fb90d100000002ba403d210000000183ec34010000000183ee32f1000000009b2e9001000000064d7b5f41000000058f839b1100000005270bb0910000000374d7bd2100000003a31c44810000000450218b4100000003a45873a10000000307e9c3c1000000020807dd2100000001d1916a4100000002ba403d210000000183ec34010000000183ee32f1000000009b2e90010000000307e8b89100000001d19094810000000183f55bc1000000009b344a410000000183e5fef1000000009b280001000000009b2998c1000000000000000,0x8654000200030000000000,6⟩,
  ⟨⟨[0,0,1,1,2,7,7,3],⟨[0,1],[]⟩⟩,[(7569,.height 7),(15503,.vote 2 3),(20768,.vote 3 4),(17045,.vote 4 5),(12724,.vote 5 6),(10634,.vote 6 7),(2032,.both 3 4),(3787,.both 4 5),(4552,.nested 5 6),(5387,.nested 6 7)],0x10000000a29dd4271000000096fe17bc100000006dd3edd010000000750b2d161000000056549eb6100000004f9a42791000000052399110100000004e078eb210000000587b33711000000050c29fc510000000425238c11000000035746e33100000002ed106ae100000003e6e2bd4100000002704ea0f100000002703602a100000001768d02810000000425309ac100000002703b33810000000231bc5dd10000000138173951000000027054183100000001382ffad10000000138175c81000000007cdae4010000000682c023c100000004e06c5d6100000002c7cb259100000002ed0d5b210000000318be6c510000000270256e1100000001a248c53100000001767fbee100000002704f845100000001382b66f1000000013812c8a1000000007cd73a8100000002ed0f7361000000017687aba100000001380b5bd1000000007cd149e100000001769b95c1000000007ce517e1000000007cd16601000000000000000,0x180610ca0008019900a008000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,0,1,1,2,7,7,5],⟨[0,1],[]⟩⟩,[(5813,.height 7),(16190,.vote 2 3),(20787,.vote 3 4),(16942,.vote 4 5),(15203,.vote 5 6),(16224,.vote 6 7),(1140,.both 3 4),(2124,.both 4 5),(2554,.nested 5 6),(3022,.nested 6 7)],0x100000007e4c7b141000000073a009881000000061d6007c100000005dadb9e01000000048657c6c1000000040782cfc100000004a0ba6041000000042303e40100000004981411210000000410511c61000000038d1ac94100000002ee6471c100000002b132c6810000000326d06961000000023e4ec741000000023e4cb0e1000000018569f10100000002c37f16e100000001ce59cac100000001c1b39f81000000011f3816a100000001ce3db421000000011f2b1681000000011f290021000000009fb3ca0100000002af0330c100000002bc58ac0100000001d211534100000001a434bc01000000015e25864100000000d2176881000000015e1febe100000000af0d4e4100000000af0b37e10000000046025d0100000001a44f380100000000d22da50100000000af1f9dc1000000004612ae8100000000d2172c8100000000460848010000000046069c81000000000000000,0x1000000850192701940001280018c8000210000800000000000000000000000000000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,0,1,1,2,7,7,7],⟨[0,1],[]⟩⟩,[(4645,.height 7),(23115,.vote 2 3),(22143,.vote 3 4),(16645,.vote 4 5),(14556,.vote 5 6),(10620,.vote 6 7),(1068,.both 3 4),(1989,.both 4 5),(2391,.nested 5 6),(2830,.nested 6 7)],0x1000000063b5589d100000005b241cdc1000000046d9844c100000004971e96a10000000358402da100000002f8571f71000000035f5067410000000328ee05e1000000037fd7717100000003178afd3100000002b3781aa1000000021ece4fd100000001fc57dca10000000275e41a9100000001a796874100000001a7a555210000000111504301000000025d36ef210000000177b1799100000001608b5b3100000000d3c875410000000177b70cf100000000d3c3d80100000000d3d2a5e10000000067daea01000000028fd804a10000000189825de10000000147f9e7a100000000c4c71ea10000000147e6733100000000a3f33e4100000000a4020c2100000000419a6f0100000001896e48a100000000c4b310e100000000a3f7d22100000000419240a100000000c4b786c100000000418e8fa100000000419a6781000000000000000,0x200031806a9c1c9e1400000d800c64000800000000001010040000000807006a0018ed0d10031da271c8138e73040000000000000000000000000000000000000000000000000,11⟩,
  ⟨⟨[0,0,1,1,2,7,7,9],⟨[0,1],[]⟩⟩,[(4894,.height 7),(21492,.vote 2 3),(24509,.vote 3 4),(20110,.vote 4 5),(12930,.vote 5 6),(9956,.vote 6 7),(1200,.both 4 5),(1920,.nested 5 6),(2989,.both 6 7)],0x1000000069672f0010000000607e837010000000531ee81e100000004ead2c501000000045cc8685100000003cd009bc10000000419e50de100000003a0a7f1e1000000031dd2ea4100000002b42340410000000260fe46d100000002a35906a10000000249eafba1000000026286fab100000001e840d1b100000001608991b1000000013ce4236100000002640fae9100000001ac6333e1000000013eca44c100000000f41be8e1000000016212459100000000f41be8e100000000a9cafa91000000007993692100000001fce75ab100000001a9e942b100000001f6cdb4d100000001ba5a4d6100000000f9d516b100000000dd30c04100000000b8504ae10000000049bd512100000000dd225a010000000049b61e010000000049b61e01000000000000000,0x125018062106000b0008da0000000000100101000001210201900c962c10c12ccc000081000000010000820010000000200000000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,0,1,1,2,7,7,11],⟨[0,1],[]⟩⟩,[(4545,.height 7),(19823,.vote 2 3),(24576,.vote 3 4),(20250,.vote 4 5),(15798,.vote 5 6),(9664,.vote 6 7),(1050,.both 4 5),(1680,.nested 5 6),(2614,.both 6 7)],0x100000006256691a100000005a128bf8100000004d36ce8010000000498ad1b41000000041167dee1000000039713bce100000003cf5bc2010000000368c03d0100000002fddbbfa10000000299dd9aa100000002499812a1000000028399b4e1000000022dd4fb01000000023be84a8100000001d0e288e1000000015a2a8ea10000000133691341000000022e3882610000000189b939a10000000132a532e100000000e87ad801000000014c7ac68100000000e87ad80100000000ab3c64e100000000797c85c100000001746363010000000182ce260100000000da65e0c100000000c15f69c100000000a12b3a8100000000407007c100000000c17e0ec100000000407f5a4100000000407f5a41000000000000000,0xc241c42040033b400c7504018400000000080003000000800601a80419ce608063b40820b090000002000200000040000020000000000000000000000000000000000,10⟩,
  ⟨⟨[0,0,1,1,2,7,7,13],⟨[0,1],[]⟩⟩,[(3956,.height 7),(19321,.vote 2 3),(23901,.vote 3 4),(20086,.vote 4 5),(16879,.vote 5 6),(12541,.vote 6 7),(651,.both 4 5),(1042,.nested 5 6),(1622,.both 6 7)],0x10000000576c4bc31000000050437ac41000000046ae73881000000041f1d8c6100000003c0fcb16100000003512c895100000003888a008100000003218c41e100000002ffc2fef100000002a13473f1000000024ee17e41000000026c126971000000021d289fa1000000020542e03100000001b8b924e100000001794d3da10000000140c2074100000001bbc537a100000001457ef331000000012fc8421100000000dc688581000000012fb5f29100000000dc59df8100000000cbbd59e1000000008c5fcbc10000000110daeba100000000f00d12e10000000078093c610000000063ff58010000000028026fc1000000007805c3a10000000028045ce10000000027fd09e1000000000000000,0x17e779f130218b27660e2040c020ccc80dcf00c76a08300700100000120000006c040030080000077f1ef9f890e100b500ee032da60427be7e00cdce6e0981e016da009a000000000f7e7f0000300e0301e006000800300000800000000000000000000000000000000000000000000000000,13⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,0,1,1,2,7,7,15],⟨[0,1],[]⟩⟩,[(4042,.height 7),(19569,.vote 2 3),(23927,.vote 3 4),(20388,.vote 4 5),(17080,.vote 5 6),(11725,.vote 6 7),(642,.both 4 5),(1028,.nested 5 6),(1600,.both 6 7)],0x10000000597be1b210000000522c001810000000480ca5d810000000438c3ce4100000003dbea8c4100000003699fa9e100000003998161810000000336a515c10000000319523ca100000002b80be4a10000000262d6cf41000000027fa376a1000000022dcbb54100000002122de56100000001c2b061c10000000188279a01000000014c61d80100000001c1c6e681000000014b1a78310000000137b1f52100000000e172768100000001378d562100000000e1552a8100000000d4f68e01000000009276240100000000eccc85c1000000007669494100000000629e5811000000002775900100000000766bd5c100000000277e294100000000276f8341000000000000000,0x1bf184862c34c1c408100c1acc80dc32ed6040c0c0400000200001bc0400c03000001cf7a438402c900f7819b3270209ef819b99382d20f05d2413b8000000003df8000c038080f018030018008000000000000000000000000000000000000000000000000,12⟩,
  ⟨⟨[0,0,1,1,2,7,7,18],⟨[0,1],[]⟩⟩,[(3501,.height 6),(3364,.height 7),(24715,.vote 2 3),(27969,.vote 3 4),(19810,.vote 4 5),(12350,.vote 5 6),(4663,.vote 6 7),(1812,.both 3 4),(259,.successor 4),(1556,.nested 5 6)],0x100000008e09006810000000814be4a8100000006bb61a3c1000000066ddd018100000005b1112541000000052bb84b81000000052af1354100000004b0b97a8100000006a888faa100000005bb8128e1000000049a5348210000000414c27f010000000362e3d401000000028533216100000001a69f5e0100000002d26bdb2100000001d2a20201000000032c29458100000001de50f481000000025866bac1000000016934430100000001a6a2088100000000c814ed81000000016937982100000000b1ab6601000000038905afa100000002f4d390e1000000022c7b632100000001a6ea9a01000000014de1a20100000001163f5c21000000006f4b360100000001163f5c21000000006f4b3601000000006f4de081000000000000000,0x442e8c00320107c10280030000000000011002190090d0e681201090288501c0000000000010000000000000,9⟩,
  ⟨⟨[0,0,1,1,2,7,7,19],⟨[0,1],[]⟩⟩,[(3361,.height 6),(3250,.height 7),(24475,.vote 2 3),(27848,.vote 3 4),(19780,.vote 4 5),(12768,.vote 5 6),(5057,.vote 6 7),(1739,.both 3 4),(228,.successor 4),(1494,.nested 5 6)],0x1000000088cbe976100000007c9144261000000067fe98b5100000006331ef8a10000000597f1cc41000000051ddb2d9100000004fe5069710000000487ca7de1000000066eda4b31000000058a2325210000000473657b9100000003f336d981000000034747f501000000026c92df810000000196ee4fc100000002bb5d2ad100000001c4abca01000000030ced792100000001cc6da0610000000243e63851000000015db96b410000000196eb9fa100000000c147bbe1000000015dace75100000000aceb940100000002d674d52100000002162cf5910000000195fe53810000000140853901000000010b1038d1000000006ad4a201000000010b196091000000006adbf501000000006ad1f1e1000000000000000,0x80b58c00190443580814000300000200200004400214300901a1d1a064021900a08500e000000000000400000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,0,1,1,2,7,7,23],⟨[0,1],[]⟩⟩,[(4801,.height 7),(22489,.vote 2 3),(26332,.vote 3 4),(19093,.vote 4 5),(15847,.vote 5 6),(6968,.vote 6 7),(1222,.both 3 4),(1049,.nested 5 6),(2199,.both 6 7)],0x100000006815407e100000005f7f874e10000000515481e7100000004daf9f3610000000469e7f321000000040614690100000003fd6d4ab100000003a5ba5101000000050e26d1b1000000046466e39100000003a0b8d2d1000000033425f94100000002bb8ac06100000001dcf86571000000014253ba910000000246fbb5d1000000018752e6210000000248f1b131000000015ebf563100000001ce57f6f1000000012375379100000001425684f100000000a32bed7100000001237f9961000000009e22cf6100000001773efd0100000000e122524100000000bba4af61000000004b0d476100000000bb9dca91000000004b07c381000000004b1011c1000000000000000,0x5591c2000d32084699060064800062004000006000240000918010350c834c8230d519834c832018d3308d4811a9000e000000000400120120000080000000000000000000000,10⟩,
  ⟨⟨[0,0,1,1,2,7,7,27],⟨[0,1],[]⟩⟩,[(2168,.height 6),(2512,.height 7),(21883,.vote 2 3),(26343,.vote 3 4),(20142,.vote 4 5),(17880,.vote 5 6),(8108,.vote 6 7),(963,.nested 5 6)],0x10000000642d10b8100000005bcebb38100000005225c70c100000004b1210381000000048eb07c410000000408cb2441000000041691c0c100000003978fb70100000003cac43c410000000344dee44100000002c5dcda8100000002fd007441000000027dfe6a81000000020566d58100000001ac4b8e0100000001ac4b8e0100000001646d1e0100000002586be2c10000000183cdf441000000016ed685c10000000109c56a21000000016758300100000000d79b500100000000d79b5001000000008fbce0010000000105eb644100000000cec7ca810000000044f35e010000000044e10e81000000000000000,0xecc0000003300c98404040000000800200004600c01a98411a67064c08c98000c000000000200400000800000000000000000000000,10⟩,
  ⟨⟨[0,0,1,1,2,7,7,31],⟨[0,1],[]⟩⟩,[(183,.height 6),(3838,.height 7),(21515,.vote 2 3),(25056,.vote 3 4),(19604,.vote 4 5),(18214,.vote 5 6),(9934,.vote 6 7),(590,.nested 5 6),(1066,.both 6 7)],0x100000005a70461c10000000533f9b2c100000004ad8c77e1000000044de454c1000000042b578f8100000003b84ce08100000003c77719e1000000035ae29981000000038b997d0100000003188ece0100000002abfa4da100000002d23782810000000267e0de410000000212d390f100000001b8f8926100000001b8f892610000000170636ac100000002227acfa10000000159aa1ea10000000159aa1ea100000000f77fa241000000018ec7882100000000f02a102100000000f02a102100000000a3193041000000007e954d81000000002a310a41000000002a333901000000000000000,0x1930000000660064c000020000000020000800005403004c98414d4c94c980a64c20100c00000080000900920000001000000000000000000000000000,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,0,1,1,2,7,7,39],⟨[0,1],[]⟩⟩,[(1854,.height 6),(4249,.height 7),(30627,.vote 2 3),(27359,.vote 3 4),(24581,.vote 4 5),(5800,.vote 5 6),(1727,.both 3 4),(3217,.both 4 5),(585,.successor 5)],0x100000006f1373371000000063bd7afa100000004da12b6d100000004c291df41000000039928a6d100000003265b5fd1000000037597e871000000031a4b1b41000000040ace5251000000038a75658100000002e4e2e32100000002172acdd100000001dc1995a100000003b6e485910000000278b0e3010000000278bcfb91000000018aad990100000002e52df54100000001a6fd654100000001a6a0472100000000d2e213a10000000293cd58f1000000018aa25181000000018aac65f100000000d1a7e00100000002125741f100000001092c3a810000000109364ef1000000006a163401000000013e2f9a61000000006a0d2e01000000006a153e61000000000000000,0x3780261898626000100000000000004731a700b8cae00010000000000000020000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,2,7,7,47],⟨[0,1],[]⟩⟩,[(2243,.height 6),(3411,.height 7),(27548,.vote 2 3),(31533,.vote 3 4),(25307,.vote 4 5),(7099,.vote 5 6),(2090,.both 4 5),(769,.successor 5)],0x100000007018496a1000000065b5c588100000005546f5c81000000050f0bdc41000000044215be4100000003a4b7b8610000000410e91881000000038df081c10000000387f050210000000321f8cc210000000292e508510000000258673c21000000020cd527410000000356d12dc10000000263da9b6100000001d5acd101000000015d67058100000002cd7ddb4100000001ccbaf2c10000000111dbb25100000000cbf80a410000000223b764a1000000015d72485100000000e2c3c20100000000972d2c010000000140e85fd100000000805872010000000080617441000000000000000,0x7f00431a70c460020000000003c01a2582c6470008000000000000400000000000000,11⟩,
  ⟨⟨[0,0,1,1,2,7,7,55],⟨[0,1],[]⟩⟩,[(1565,.height 6),(3892,.height 7),(30018,.vote 2 3),(28745,.vote 3 4),(29394,.vote 4 5),(4928,.vote 5 6),(1458,.both 3 4)],0x1000000063e0ada4100000005a1ea974100000004c69d6be1000000045d6686c1000000040991e08100000003a1afcf9100000003883b20a10000000318e2764100000004c64883f10000000403826d91000000032b46afe100000002ca0dda01000000022ded970100000002bac1063100000001c46f1921000000025ab792e1000000018650a78100000002ca6ce7c100000001df75a541000000021ea045e1000000014e0d940100000001ebb92fc10000000100c1ed41000000018653a39100000000deb3b80100000000dfe2ff1100000000598cce0100000000598f3141000000000000000,0x30080410400080000000002030144c001800c0000000000000080000000000000000,9⟩,
  ⟨⟨[0,0,1,1,2,7,7,63],⟨[0,1],[]⟩⟩,[(1299,.height 6),(4067,.height 7),(29055,.vote 2 3),(31156,.vote 3 4),(30892,.vote 4 5),(3531,.vote 5 6)],0x100000006498de60100000005b00824010000000516826201000000047cfca001000000047cfca00100000003e376de0100000003e376de010000000349f11c01000000047cfca00100000003e376de0100000002b06b5a0100000002b06b5a010000000216e5980100000003170efc810000000216e598010000000216e59801000000017d5fd601000000032e812f010000000245c9fd0100000001d16e6401000000015d12cb010000000245c9fd01000000015d12cb01000000015d12cb0100000000e8b73201000000004a545201000000000000000,0x180400020010000000002c06040700040000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,2,7,7,71],⟨[0,1],[]⟩⟩,[(26849,.height 7),(19661,.vote 5 6),(5072,.successor 2),(10889,.gap 3 6),(10143,.both 4 5),(16229,.nested 5 6),(11158,.successor 6)],0x10000001425735081000000123949036100000010b916c9b1000000124e9441610000000f9f8bd2210000000d5b2522510000000bdaffc3b10000000c81760dd10000000ea80643f10000000d5b2c4df10000000c817f0451000000087d06a1f100000007ebe870e10000000dec41887100000008d40d3a9100000008d417fc01000000042fff270100000012ea4b4ef10000000c8fed70610000000c8ff831d1000000076d21f3510000000c8ff2b391000000076d1d5f71000000076d2656010000000381d8a2010000000af3c4be610000000615a1bdd10000000615aab451000000026f0f53e10000000615a62071000000026f0baa61000000026f12d601000000000000000,0x1800000000000,5⟩,
  ⟨⟨[0,0,1,1,2,7,7,79],⟨[0,1],[]⟩⟩,[(22914,.height 7),(9006,.vote 3 4),(22092,.vote 5 6),(1957,.nested 0 1),(2446,.successor 2),(12231,.both 4 5),(19569,.nested 5 6),(9785,.successor 6)],0x100000015d24f5a510000001393f93ea10000001336e48bd100000013c3efe7610000001229e22b210000000fde0749d10000000f776491b10000000f752378d10000000ceec0f1710000000b771d9cf10000000b312b926100000009ff7a487100000009b9883de10000000d3cf28e0100000009c84f0b1100000005de90fb810000000466eda70100000011a2da6cf10000000d34b7886100000009c82d795100000007562286110000000ac9e7de1100000007563041b10000000466df010100000002ef3f560100000007563470d100000002ef42aee100000002ef4dab61000000000000000,0x240000000000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,0,1,1,2,7,7,87],⟨[0,1],[]⟩⟩,[(27028,.height 7),(10482,.vote 4 5),(27354,.vote 5 6),(13514,.gap 3 6),(10811,.nested 5 6),(10811,.successor 6)],0x1000000167406c041000000132e4f2f4100000014f024f5e100000015b173f5c10000000f67b674410000000de512f6410000000ee596fde10000000ee595292100000013efa0ee4100000010ea59f24100000010ea5733210000000adfcbfa410000000adfca25810000000c891bfb81000000067e8e03810000000a78b3c40100000004d53fd7010000001398e234610000000c590494c10000000e7fba06c1000000084e824aa10000000b2d259d01000000056fea9101000000084e86de81000000039ff1b601000000078d2ce2210000000305435281000000030546fc01000000000000000,0x220000000000000,4⟩,
  ⟨⟨[0,0,1,1,2,7,7,95],⟨[0,1],[]⟩⟩,[(22454,.height 7),(11864,.vote 3 4),(18936,.vote 4 5),(27500,.vote 5 6),(12831,.nested 5 6),(6415,.successor 6)],0x100000019cdcf67010000001758091cc100000017fabe7a71000000171664e9c100000015825ff54100000012b9e4540100000013d81085610000001268f5a3a10000001248696cc10000000fc5ff6ac10000000e56e489010000000dfb21ef410000000c8c070d810000000ac125e881000000072b724481000000072b724481000000056094c90100000013285ca9a10000000e10f035c10000000bf32ccdc100000008f661252100000008f665b9010000000560a36f010000000560a36f010000000395c24a010000000395bea081000000000000000,0x92100000000,4⟩,
  ⟨⟨[0,0,1,1,2,7,7,103],⟨[0,1],[]⟩⟩,[(20677,.height 7),(11582,.vote 3 4),(1516,.vote 4 5),(10640,.vote 5 6),(5951,.successor 1),(7443,.successor 2),(9592,.gap 3 6),(8936,.both 4 5),(12578,.nested 5 6),(11085,.successor 6)],0x10000000f1afb8a010000000e37d2bc810000000cfd53f8410000000d236333c10000000d1aff4081000000091db87d8100000008b38db2410000000809449ec10000000b3344b9010000000ab84d3b01000000091cab9f81000000066e959b01000000055c29de010000000d9437f681000000072598dd810000000725876001000000033749b8010000001007411b01000000096d3ca98100000009166c240100000004e13260010000000ab8683681000000055c341b41000000055c2588010000000224dbd001000000066eaac2010000000224e779010000000224dbd001000000000000000,0x20400000040000,5⟩,
  ⟨⟨[0,0,1,1,2,7,7,111],⟨[0,1],[]⟩⟩,[(3545,.height 0),(17796,.height 7),(11563,.vote 3 4),(32011,.vote 5 6),(1105,.nested 0 1),(4927,.successor 2),(10958,.both 4 5),(12064,.nested 5 6),(6032,.successor 6)],0x1000000136ae8b4c1000000110ed4b1f10000000dcdfc3ca10000000f15ec2ec10000000f1640bb010000000d25bd51a10000000b2cd804a10000000b2cd6be610000000a849ee2e1000000093410706100000007e372b4c100000007e37e54610000000692e098c10000000c4cd289f100000008c3c12a21000000054248700100000003f1b654010000000de21fb5a10000000a0cb1e20100000006a2b81071000000050ba93ac10000000a0e931b210000000692cfcc7100000003f1b6540100000002a124380100000002a11b9ec1000000000000000,0x90000000000000000,4⟩,
  ⟨⟨[0,0,1,1,2,7,7,119],⟨[0,1],[]⟩⟩,[(24067,.height 7),(7323,.vote 3 4),(16621,.vote 4 5),(39956,.vote 5 6),(12033,.gap 3 6)],0x1000000142c516e01000000117bc17501000000117bc17501000000102375cf010000000d72ed29010000000c1aa183010000000c1aa183010000000ac255dd01000000117bb2cf010000000ecb22d6010000000cc6b50681000000096a0a37010000000811be91010000000cc6b5068100000007659514810000000ac23d7301000000056127450100000014ba4f87010000000d72cfdd010000000de5878a010000000811afeb010000000f888e0c010000000811afeb010000000a1612be0100000005611ff20100000002b088a601000000000000000,0x2200000000000000000000002000000000000000,6⟩,
  ⟨⟨[0,0,1,1,2,7,7,127],⟨[0,1],[]⟩⟩,[(19162,.height 7),(10333,.vote 3 4),(16554,.vote 4 5),(53951,.vote 5 6)],0x100000016d516490100000014b6e44881000000146db1450100000012dd472a810000001346101e0100000010d737e0010000001121d570010000000efd9ac2010000001121d570010000000efd9ac2010000000cd96014010000000cd96014010000000ab52566010000000c709720810000000890eab8010000000890eab801000000066cb00a010000000e94d1ce810000000ab52566010000000890eab801000000066cb00a010000000a4c5c7281000000066cb00a01000000066cb00a010000000448755c01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,0,1,1,2,7,9,2],⟨[0,1],[]⟩⟩,[(2472,.height 4),(2472,.height 5),(4682,.height 7),(30651,.vote 2 3),(19588,.vote 3 4),(15951,.vote 4 5),(8451,.vote 5 6),(13261,.vote 6 7),(88,.successor 3),(2385,.both 6 7)],0x10000000b083fb57100000009f25964a100000008c355336100000007bc7aa301000000076baf0b01000000065acca50100000006977e476100000005869be1610000000581b60c2100000004b289335100000003de534a810000000424f82dc10000000350c76a2100000003de415fc100000002c34f07910000000235e778e100000001a865e2e100000003d4245ab10000000309fd9a81000000038d6ae2b100000002c344228100000001d785a9710000000161a4ca810000000161a4ca81000000008d774ba10000000770b849e100000006a18d9ee100000004f92628e100000003de33d0b10000000350beb2e100000003051d37d1000000027cac04d100000001ef31c1d10000000235d6a51100000001a86187410000000235dc93d10000000161a4ca8100000000d43d3bd1000000008d774ba100000001ef12480100000001a858d00100000000d42c6801000000008d72f001000000008d72f001000000000000000,0x29901200000000090400009052420200400300000800000000000000,7⟩,
  ⟨⟨[0,0,1,1,2,7,9,3],⟨[0,1],[]⟩⟩,[(2337,.height 4),(2337,.height 5),(4491,.height 7),(30657,.vote 2 3),(19739,.vote 3 4),(15716,.vote 4 5),(9297,.vote 5 6),(13088,.vote 6 7),(83,.successor 3),(2254,.both 6 7)],0x10000000a7c9f7961000000097d8650c1000000085d3a89410000000762dec6010000000716826f010000000612abe101000000064c0dc9410000000548373b41000000053be9b701000000047fad416100000003b5362f0100000003f8092f81000000032d9489c100000003b264b8f100000002a5fdcd510000000220480a410000000198ab3e4100000003a52a681100000002e42e207100000003624db51100000002a1516d7100000001c3624021000000015301ee71000000015301ee7100000000897b58c10000000644a23c4100000004b3760a4100000003a800d1a1000000032249d8410000000259bfde6100000001d40678610000000216d978e10000000191227f810000000216e32b61000000014e496f7100000000c893ac610000000085b48cc100000001d408e50100000001912c320100000000c89619010000000085b966010000000085b96601000000000000000,0xd3101200000000120000024049208000200060000004000000000000000,7⟩,
  ⟨⟨[0,0,1,1,2,7,9,5],⟨[0,1],[]⟩⟩,[(1410,.height 4),(1410,.height 5),(3369,.height 7),(6213,.vote 1 2),(31927,.vote 2 3),(19652,.vote 3 4),(13081,.vote 4 5),(8475,.vote 5 6),(13054,.vote 6 7),(50,.successor 3),(1360,.both 6 7)],0x1000000074622bd0100000006967f5c0100000005e6db650100000005317fc20100000004fadb610100000004485bdf01000000047c23890100000003c6c7e60100000003cf57e40100000003480ba90100000002c0bf230100000002e35cdb01000000025c10a00100000002a2c0220100000001f7636e8100000001a6b59301000000014207a60100000002f9216a010000000241a12501000000023af88e0100000001c565d301000000015aa7750100000000fbb2150100000000fbb215010000000078acf801000000034f24110100000002d61eea01000000025d192d0100000001e4140601000000011a61bf0100000000f209b8010000000142b8e50100000000c9b3028100000000790527010000000050adb6010000000142b9300100000000f20ae4010000000050ae4c010000000050ae4c01000000000000000,0x1a605e2240000000002470000080000400008c8c25208000008000000c0000000080000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,0,1,1,2,7,9,7],⟨[0,1],[]⟩⟩,[(1353,.height 4),(1353,.height 5),(4186,.height 7),(28561,.vote 2 3),(19087,.vote 3 4),(16241,.vote 4 5),(12392,.vote 5 6),(15474,.vote 6 7),(48,.successor 3),(1305,.both 6 7)],0x1000000085d617501000000079992810100000006cac84261000000060c76590100000005d806de1100000005117964c1000000053dac1a610000000479dd2661000000049d5b693100000004004220310000000363283c8100000003845e722100000002e7452921000000031d775881000000026b64cdd1000000021dfa5fe100000001a21881e100000003308cc071000000028e464fc100000002945962f100000001f73f7f4100000001ac1760f10000000135b328410000000135b3284100000000aa5730a100000002b8c265e100000001d08063e1000000010ef7125100000000e83f97410000000135acbd5100000000c18ad4410000000074206651000000004d6a20a100000000e8420201000000004d6b5601000000004d6b5601000000000000000,0xd30c024000000000024000000000c88252080000010000008000000001000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,2,7,9,9],⟨[0,1],[]⟩⟩,[(2502,.height 4),(12742,.height 7),(59902,.vote 2 3),(1304,.vote 3 4),(1137,.vote 4 5),(6164,.vote 6 7),(104,.nested 2 3),(1766,.both 4 5),(8345,.nested 6 7),(6034,.slope 5 6)],0x100000009d791b551000000085f9f84b1000000079a1fb07100000005de3773d10000000714328141000000054f8a34110000000639cdd591000000047dd144e100000006b3a8e711000000057a60b5110000000304d6991100000002da7459010000000208bcdef100000005cca4dea100000004ea11249100000003711678c100000002f2cf338100000006aede7061000000056803a49100000005e669ad41000000049d1ff6c10000000346c22d8100000002750d9db100000002750d9db100000000fb992e01000000034fb840a10000000208dc8a7100000002c932c5a1000000018b02cbf10000000011934660ffffffff93bafd01000000027512319100000000fb9cd78100000004650003c100000003675b6a210000000392b1e32100000002a5e7bce100000001797a48e100000000fba4e9c100000000fba4e9c1000000000000000,0x28f8392918000086242400704506601010481030000000000000,8⟩,
  ⟨⟨[0,0,1,1,2,7,9,11],⟨[0,1],[]⟩⟩,[(3269,.height 4),(3269,.height 5),(3269,.height 6),(5878,.height 7),(59391,.vote 2 3),(3801,.vote 3 4),(7047,.vote 4 5),(14076,.vote 6 7)],0x10000000e4c425e010000000cba456e810000000b075b8a8100000009814b958100000009a4220a810000000808b41d0100000009148c3a810000000772f8d08100000009ee556701000000088b1be701000000066089b00100000005ea6cdf01000000051c7d250100000006b7eb1281000000051c7d250100000004616f6701000000035bbcc6010000000622a14c8100000004bf67cc8100000005c51a6d810000000461e0ed810000000323f9df01000000028e3e9281000000028e3e928100000001505784010000000404cb950100000003a744b601000000026f83240100000001d3a25b0100000001d3a25b0100000000bb0dbe01000000028eb019010000000231293a010000000118949d0100000000bb0dbe0100000000bb0dbe01000000000000000,0x147a9023000000c2240a3808c240200080000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,0,1,1,2,7,9,13],⟨[0,1],[]⟩⟩,[(2036,.height 4),(2036,.height 5),(4779,.height 7),(8737,.vote 1 2),(51987,.vote 2 3),(13648,.vote 3 4),(6405,.vote 4 5),(8474,.vote 6 7),(1897,.both 6 7)],0x10000000884573b6100000007871c9261000000063615a091000000058ca7406100000005a9a5206100000004bbd987b10000000530e2adf1000000043f19def1000000055af72c410000000497fc9f4100000003786d9a910000000380631f1100000002d38076d100000003baa6606100000002d38076d1000000024f0cf84100000001ce4cf3e10000000447517271000000033fe80fc100000003366b38f1000000028cfcd8c100000001f27398710000000169bc4cc10000000169bc4cc100000000ace338a100000002e1e027f1000000024688f5410000000123486941000000012348694100000000748682a100000001d200e001000000015d80a80100000000748038010000000074803801000000000000000,0xe0c9007100000a391a246148d0884801a9904612460444400c9022410010006000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,2,7,9,15],⟨[0,1],[]⟩⟩,[(1745,.height 4),(1745,.height 5),(1745,.height 6),(3929,.height 7),(10363,.vote 1 2),(54619,.vote 2 3),(10776,.vote 3 4),(5593,.vote 4 5),(9486,.vote 6 7)],0x100000008b490b20100000007ae618e01000000067645a70100000005a2034601000000060e5735010000000518cc5201000000056c019701000000047676b4010000000618dc1401000000054499b30100000003ef4a360100000003e0b06b01000000032bac160100000004129d2e01000000032bac160100000002c7d2900100000002257cf20100000004b4f2cc01000000035d7dfe010000000363b83b01000000028f75da0100000002382ba9010000000195d60b010000000195d60b0100000000e0d1b60100000001f33f9e0100000000f99fcf0100000000f99fcf010000000063d98601000000012b8c92010000000063d986010000000063d98601000000000000000,0x7064838800000a391a2461234042801a8e48246152112801a421200400c0000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,2,7,9,18],⟨[0,1],[]⟩⟩,[(2831,.height 5),(2831,.height 6),(2831,.height 7),(30653,.vote 2 3),(27621,.vote 3 4),(18411,.vote 4 5),(10609,.vote 5 6),(4213,.vote 6 7)],0x10000000a70da7d01000000097ddde601000000088ae14f010000000797e4b8010000000797e4b80100000006a4e8210100000006a4e8210100000005b1eb8a010000000653e944010000000560ecad01000000046df0160100000004beeef30100000003cbf25c0100000002d8f5c5010000000236f80b010000000287f6e80100000001e5f92e01000000037af37f0100000002d8f5c5010000000329f4a2010000000287f6e801000000021bf86c010000000194fa510100000000f2fc970100000000a1fdba01000000037af37f0100000002d8f5c5010000000236f80b010000000287f6e80100000001e5f92e0100000000f2fc970100000000a1fdba0100000000f2fc970100000000a1fdba01000000000000000,0x200a4240000012000d8208040000a00040000000,6⟩,
  ⟨⟨[0,0,1,1,2,7,9,19],⟨[0,1],[]⟩⟩,[(2772,.height 5),(2772,.height 6),(2772,.height 7),(31070,.vote 2 3),(27172,.vote 3 4),(18209,.vote 4 5),(10696,.vote 5 6),(4537,.vote 6 7)],0x10000000a39263c01000000094b3a0801000000085d4dd401000000076f61a001000000076f61a0010000000681756c010000000681756c010000000593893801000000063226b00100000005443a7c0100000004564e480100000004a59d040100000003b7b0d00100000002c9c49c01000000022b272401000000027a75e00100000001dbd86801000000036862140100000002c9c49c010000000319135801000000027a75e0010000000210b79001000000018c89ac0100000000edec3401000000009e9d780100000002c9c49c01000000022b272401000000027a75e00100000001dbd8680100000000edec3401000000009e9d780100000000edec3401000000009e9d7801000000000000000,0x20289240000012000298104020000900000000c000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,0,1,1,2,7,9,23],⟨[0,1],[]⟩⟩,[(2027,.height 5),(2027,.height 6),(2027,.height 7),(4609,.vote 1 2),(31043,.vote 2 3),(26406,.vote 3 4),(16594,.vote 4 5),(10463,.vote 5 6),(4803,.vote 6 7)],0x10000000779c4510100000006cbc9be01000000061dcf2b01000000056fd49801000000056fd4980100000004c1da050100000004c1da05010000000413df72010000000487dbd40100000003d9e14101000000032be6ae010000000365e4df0100000002b7ea4c010000000209efb9010000000195f3570100000001cff18801000000015bf5260100000002f1e87d010000000243edea010000000243edea0100000001cff188010000000195f357010000000121f6f50100000000adfa93010000000073fc62010000000195f35701000000015bf5260100000000adfa93010000000073fc62010000000073fc6201000000000000000,0x2144cf10000011908240801a649020202200044000000800000000000,9⟩,
  ⟨⟨[0,0,1,1,2,7,9,27],⟨[0,1],[]⟩⟩,[(2633,.height 5),(2633,.height 6),(2633,.height 7),(9950,.vote 1 2),(43353,.vote 2 3),(16205,.vote 3 4),(13391,.vote 4 5),(5181,.vote 5 6),(4020,.vote 6 7)],0x1000000096349b30100000008814bb2010000000753f9060100000006bd4fb00100000006bd4fb0010000000626a65a01000000062df20701000000054bf4060100000005e29d5c0100000005009f5b01000000041ea15a010000000469f605010000000387f8040100000002a5fa0301000000020f50ad01000000025aa5580100000001c3fc0201000000033ca3590100000002a5fa030100000002f14eae01000000025aa5580100000001f63474010000000178a7570100000000e1fe01010000000096a95601000000025aa5580100000001c3fc02010000000096a9560100000000e1fe01010000000096a95601000000000000000,0xe1000e20000a65240c90a641000d4ca4064824820049210000300000000000000,7⟩,
  ⟨⟨[0,0,1,1,2,7,9,31],⟨[0,1],[]⟩⟩,[(1889,.height 5),(1889,.height 6),(2135,.height 7),(8925,.vote 1 2),(33930,.vote 2 3),(21347,.vote 3 4),(15212,.vote 4 5),(9503,.vote 5 6),(5170,.vote 6 7)],0x10000000752f8ad0100000006a9cc92010000000600a077010000000557745c010000000557745c0100000004ae48410100000004ae48410100000004051c260100000004783cce0100000003cf10b3010000000325e49801000000035bf00b0100000002b2c3f0010000000210a19701000000019d80ef0100000001d38c620100000001606bba0100000002ec5444010000000238998601000000023899860100000001c578de010000000192f24c01000000011fd1a40100000000b73f9f01000000007a2a6a01000000014444b201000000006c16e601000000006c16e601000000000000000,0xa608930800001ad28818001a20400018d642448001204000112080000000180000000000000000,7⟩,
  ⟨⟨[0,0,1,1,2,7,9,39],⟨[0,1],[]⟩⟩,[(3160,.height 6),(5240,.height 7),(39586,.vote 2 3),(25739,.vote 3 4),(22643,.vote 4 5),(390,.nested 2 3),(195,.successor 3),(2762,.both 4 5),(285,.successor 5)],0x100000008712d44610000000783694bc100000005cd3e5f8100000005866804810000000507a93ba10000000432fcb67100000004924fdda100000003de33987100000004770ce6a100000003de1d4a21000000033474b94100000002dfa7b02100000002818231a100000004dd4f22c100000003a644846100000002c3ac8d0100000002367b8801000000037db662c100000002dfa7ca61000000030d00ba81000000028adaf5c1000000018c4f212100000001377adf4100000002367ba8d1000000011b87020100000002a6a2b9a100000001a825abd100000000fe7ced0100000000a9a89e0100000000a9a8b841000000000000000,0x1000000000000181284000000006000000000200000000,8⟩,
  ⟨⟨[0,0,1,1,2,7,9,47],⟨[0,1],[]⟩⟩,[(53,.height 6),(5521,.height 7),(39953,.vote 2 3),(25828,.vote 3 4),(26038,.vote 4 5),(2558,.vote 6 7),(49,.both 4 5)],0x100000006d15e21310000000631ca8e61000000058fc5654100000004f2a368c100000004efc5e7910000000450f1c2d100000004537e1f1100000003b4cd2611000000050b5ef2e1000000046d4ca3e100000003312805e10000000325b6d4c1000000028de1179100000002a4f6cce10000000203fc5711000000029bef360100000001fc760401000000044db32da100000003afd88b7100000003b159cf410000000313998de10000000273b9c3d100000001d74604a10000000141ef1541000000013bea060100000000078d9f010000000003085e0100000000030287a1000000000000000,0x604006000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,0,1,1,2,7,9,55],⟨[0,1],[]⟩⟩,[(3390,.height 6),(3390,.height 7),(38147,.vote 2 3),(26414,.vote 3 4),(24327,.vote 4 5),(4333,.vote 5 6)],0x100000007e4b63f010000000722bc0b0100000005ffc4bd01000000059ec7a301000000059ec7a301000000050d4bfc01000000053dca8901000000048683970100000004ecda5201000000042ae01e010000000368e5ea0100000003c9e3040100000003028f2f010000000368e5ea010000000286975801000000028697580100000001e4f1820100000002a6ebb6010000000245ee9c010000000245ee9c0100000001e4f182010000000183f468010000000122f74e010000000122f74e0100000000c1fa34010000000122f74e0100000000c1fa3401000000000000000,0x1000000000000002000000080000000000000000c0000000,8⟩,
  ⟨⟨[0,0,1,1,2,7,9,63],⟨[0,1],[]⟩⟩,[(569,.height 6),(3612,.height 7),(9107,.vote 1 2),(37269,.vote 2 3),(25623,.vote 3 4),(23291,.vote 4 5),(529,.vote 6 7)],0x100000004d26abe01000000045acc2f0100000003d2e62501000000036b8f1101000000036b8f110100000002fc143f81000000030437fd010000000294bd2b8100000003934c6801000000031badd901000000022c70bb01000000022c70bb0100000001b4d22c01000000029ce0e90100000001b4d22c0100000001b4d22c01000000013d339d0100000002d3618c01000000026c0a7801000000026c0a78010000000204b36401000000019d5c50010000000136053c010000000136053c0100000000ceae280100000000208ef601000000000000000,0x1000000060000700000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,2,7,9,73],⟨[0,1],[]⟩⟩,[(25789,.height 7),(36538,.vote 2 3),(582,.nested 2 3),(5956,.successor 3),(10630,.gap 4 6),(9902,.both 5 6),(10602,.successor 6)],0x1000000132a923b4100000011ef0e4061000000122acea2710000000ec40c8cd1000000146f7c75c100000010bedf0c4100000010fa9f6e510000000d93ded5510000000d66e9ad410000000c63c690c10000000a038430210000000b25129fa100000008996215010000000a038729610000000899668ae10000000542f6bb610000000412cd79c100000011c37005610000000e574243610000000f8eef00510000000c3840f121000000095593e96100000007368fabf10000000736936381000000036501d2010000000a6bef922100000007eb787101000000082738d31100000005f09e8271000000039058866100000002603deac1000000026040e401000000000000000,0xa60000000000000,5⟩,
  ⟨⟨[0,0,1,1,2,7,9,75],⟨[0,1],[]⟩⟩,[(25509,.height 7),(37070,.vote 2 3),(577,.nested 2 3),(5935,.successor 3),(10529,.gap 4 6),(9808,.both 5 6),(10572,.successor 6)],0x100000012f4f425c100000011c077b4c100000011fb9b57010000000e9d1e9f01000000143ad6e78100000010932f94c100000010ce5337010000000d6fd751010000000d415127c10000000c42aa1d8100000009e824e9010000000b04fe2e01000000088072eb0100000009e8268d0100000008807561010000000533251b010000000405e043010000001232c200810000000e2ceceac10000000fee09da010000000c11774d010000000938e9b601000000071d765601000000071d7863010000000356b3b60100000007d84281c100000005e22d72010000000387b8f081000000025a77c201000000025a796601000000000000000,0xa60000000000000,5⟩,
  ⟨⟨[0,0,1,1,2,7,9,77],⟨[0,1],[]⟩⟩,[(21918,.height 7),(32446,.vote 2 3),(6437,.successor 3),(9656,.both 4 5),(17990,.both 5 6),(11552,.successor 6)],0x100000010d6b901410000001075e0d6e100000010c38019b10000000de6b2aa91000000128b7cd0c10000000f4d5f04410000000f9afe47110000000cbe2ee7110000000bc7f452410000000b214cbf41000000094473daa100000009a643052100000007b91b5d8100000009446ff8e100000007b9158ae100000004a2375fe10000000379adc9c100000010242d98910000000d19e7a2f10000000cec3693c10000000a6d2301a100000007a7be209100000005cadde8f100000005cad90ec1000000025125b401000000077f1a9dd100000005cad8b5b10000000251256cc10000000251218b01000000000000000,0xa60000000000,5⟩,
  ⟨⟨[0,0,1,1,2,7,9,79],⟨[0,1],[]⟩⟩,[(21841,.height 7),(32684,.vote 2 3),(6415,.successor 3),(9622,.both 4 5),(17927,.both 5 6),(11512,.successor 6)],0x100000010c79f97010000001067251c1100000010b47e02d10000000dda3f2741000000127ac6ca610000000f3f93de810000000f8cecc5410000000cb2b097010000000bbd6771410000000b1759ad41000000093c28a3d1000000099d91eef100000007b2262aa1000000093c1f587100000007b2183991000000049e0cbeb10000000376863661000000103f73ffc10000000d0e1410d10000000d3df908e10000000a63ba2d5100000007a0d3e7d100000005c5a2de6100000005c5974031000000024f07b60100000005c5a6d791000000024f142f21000000024f0ae3c1000000000000000,0xa60000000000,5⟩,
  ⟨⟨[0,0,1,1,2,7,9,91],⟨[0,1],[]⟩⟩,[(24381,.height 7),(40735,.vote 2 3),(5131,.vote 4 5),(826,.nested 2 3),(5578,.successor 3),(14050,.both 5 6),(9298,.successor 6)],0x1000000162733d5c1000000143d445ba10000001403ab169100000010dfb629310000001573a4dc11000000120b202b8100000011d537f9010000000e8d47593100000012ef4ffcc100000010db4327410000000d7c39b6e10000000e9be871610000000b3cdf0101000000086daa8c8100000006be29201100000006be21b5a1000000050e9f76410000001252eb7d010000000ee5418ae10000000ef394f6410000000bcfa008e10000000b3ccee401000000086d9e0191000000050e959301000000035f0e6201000000050e8bdea1000000035f099f41000000000000000,0x208000000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,0,1,1,2,7,9,95],⟨[0,1],[]⟩⟩,[(23803,.height 7),(43850,.vote 2 3),(4599,.vote 4 5),(4965,.successor 3),(13874,.both 5 6),(8909,.successor 6)],0x100000015a00c5d61000000139fa4ab21000000139fa4ab210000001085c255c100000014dd790e2100000011987642f1000000118d3cecf10000000e4f6463b10000001285c23841000000106acc96410000000d50ea40e10000000e5fb5dae10000000b18b2cf0100000008528e418100000006a864911100000006a8726ba100000004fe4a454100000011e8a004a10000000eaec22a210000000eb63ec6410000000b9c5c70e10000000b6c781ff1000000085295ca9100000004fe5cbe0100000003543dd40100000003543a0141000000000000000,0x410000000,4⟩,
  ⟨⟨[0,0,1,1,2,7,9,111],⟨[0,1],[]⟩⟩,[(13285,.height 7),(67756,.vote 2 3),(11654,.vote 4 5),(7168,.vote 5 6),(138,.both 4 5)],0x10000000e1be7bf210000000ca1b21bc10000000ca36130a10000000b27df85e10000000d0a6e80910000000b8dfa16b10000000b8fa92b910000000a142780d10000000bd1314a210000000a590dc921000000082e89df6100000008dcf78a21000000071ad1da510000000609c72cc1000000048973e5a100000005f058fc01000000047442bd010000000a5958134100000008dd8c1e6100000008e1c926810000000766477bc100000005e4cb0c21000000046cf1d5410000000309209e8100000002f82c7e0100000000087a1041000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,2,7,9,127],⟨[0,1],[]⟩⟩,[(24978,.height 7),(59647,.vote 2 3),(15375,.vote 5 6)],0x1000000191fa30601000000165502b00100000015dc39aac10000001277a3e101000000165502b001000000138a625a01000000138a625a010000001088f47981000000165502b001000000138a625a010000000fad038b0100000010bfc204010000000dbe5423810000000df521ae010000000b2a8158010000000b2a815801000000085fe1020100000010bfc204010000000df521ae010000000df521ae010000000b2a8158010000000b2a815801000000085fe10201000000085fe10201000000059540ac01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,2,7,11,2],⟨[0,1],[]⟩⟩,[(11437,.height 7),(36969,.vote 2 3),(8966,.vote 3 4),(6476,.vote 4 5),(17690,.vote 6 7),(560,.nested 2 3),(508,.successor 3),(3329,.both 4 5),(6202,.both 5 6),(7863,.nested 6 7)],0x10000000d6f5ffd010000000bfb754ef1000000094e630c7100000008c97792d1000000080ebe6b81000000070e517cb1000000073c5962f10000000663fe3b1100000007d806dfd100000006ca5a9e91000000050f3c8d91000000050f18ab0100000003fe89e04100000005978d235100000003fe8cad710000000332156be100000002658d4ac100000004649a6df100000003fe707ab100000002a99a064100000001ff3b27d100000001ff3df50100000000cc8184010000000970dd07b10000000863331ba100000005fdb6e3810000000464a55c6100000003fe7b6921000000043fc00dd10000000398548e9100000002a9b8019100000002a9a7246100000001ff461641000000033209c1f100000001ff48e3710000000132d1a1e100000000cc8a42c100000002cb9fe39100000002657211610000000132b02bf100000000cc7a9be100000000cc7cd9a1000000000000000,0x420200000010001400001000800400000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,0,1,1,2,7,11,3],⟨[0,1],[]⟩⟩,[(10143,.height 7),(35175,.vote 2 3),(11122,.vote 3 4),(9904,.vote 4 5),(1417,.vote 5 6),(15864,.vote 6 7),(497,.nested 2 3),(451,.successor 3),(2953,.both 4 5),(5501,.both 5 6),(6973,.nested 6 7)],0x10000000c00389d710000000b1a2693a100000008f0e96d110000000844adb201000000079f10af3100000006bba72c1100000006e46538e1000000062488ec610000000690f88ef1000000060598a07100000004a52d9a2100000004cdae4f3100000003c79baff100000004f5a53a01000000038ad8729100000002d578c0d1000000022015bea100000003e58440e1000000038adb75a1000000025c8e2d4100000001c56d503100000001c579b34100000000b5638c0100000007e9eb122100000005c9d5bc81000000045f09633100000004046097f100000003300a7071000000027ab2c01100000002ad83ab31000000020222d1f100000002d57a6b6100000001c55f9491000000010fffe2d100000000b54ea6a1000000027ac27c81000000022018d221000000011005b66100000000b55a4dc100000000b56436a1000000000000000,0x20000000300006000006006001000000000,7⟩,
  ⟨⟨[0,0,1,1,2,7,11,5],⟨[0,1],[]⟩⟩,[(1065,.height 4),(1065,.height 5),(4256,.height 7),(28124,.vote 2 3),(17380,.vote 3 4),(16689,.vote 4 5),(10751,.vote 5 6),(19607,.vote 6 7),(38,.successor 3),(1027,.both 6 7)],0x100000007fafdff0100000007455fdb01000000068b686f0100000005d5ca4b0100000005a82c64d100000004f4b71e4100000005178124210000000461e300210000000499611e1100000004023b4511000000036b11a5810000000385291b6100000002ee034261000000030964fda1000000026de5dca100000002341af0a100000001b7141aa10000000267d8194100000001d0e11d9100000001afa809710000000136f6b4e10000000136f6b4e100000000bd1588e1000000027b71fe3100000002245e9ea100000001c4a03c31000000016d8cdca100000000d546467100000000b6c2a7c100000000f3be91710000000098500691000000005b651a71000000003ce908e100000000b6d1c201000000003cf09601000000003cf09601000000000000000,0x100091812000000000000c0001808000000624429404c00c001c000000001c00100c0000080000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,2,7,11,7],⟨[0,1],[]⟩⟩,[(1040,.height 4),(1040,.height 5),(4010,.height 7),(25084,.vote 2 3),(19458,.vote 3 4),(17616,.vote 4 5),(13192,.vote 5 6),(17519,.vote 6 7),(37,.successor 3),(1004,.both 6 7)],0x10000000794ae3d0100000006e780be01000000062da554010000000588e9c401000000055c5e2d4100000004b14d2a0100000004cf0e5a01000000042619d281000000045811254100000003c8a4d64100000003393705010000000352b9348100000002c34ce58100000002e19e8661000000024d65e6a10000000211e97381000000019c0258810000000249f2df0100000001bb719e61000000019850fca10000000126abae610000000126abae6100000000b03a2b810000000217c6ea81000000016531248100000000d06b6cc100000000b29e630100000000ee1df6c10000000094d479e100000000595806c1000000003b8e018100000000b2872001000000003b826001000000003b826001000000000000000,0x123812000000000000004400000001123024080100010000000c0000000000800000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,0,1,1,2,7,11,9],⟨[0,1],[]⟩⟩,[(3363,.height 4),(11889,.height 7),(61770,.vote 2 3),(2156,.vote 4 5),(9366,.vote 6 7),(29,.nested 2 3),(491,.both 4 5),(6589,.nested 6 7),(4346,.slope 5 6)],0x10000000a8d315c01000000090fb89691000000088eaf243100000006b59ff7e10000000813178271000000062f9885e100000007467ea0b100000005651176d100000007f91154a100000006b32cfc6100000004268fe4e100000003dabda0f1000000031037c0b10000000603e55ed10000000522aa0cb100000003e4287ac1000000033d238581000000052d4c8f8100000004bdf37681000000035be95df1000000029165db510000000291538bd1000000012f44b80100000003a6a09ef1000000025ac3fe61000000033535b34100000001eb6ae561000000009d8b7571000000002e338b41000000022c7e40b100000000de9a1581000000030b3c5dd10000000289142131000000014dfbea7100000000dea65de100000000de97b7e1000000000000000,0xa3e07091800004184848001c08a0cc0600100000000000000,8⟩,
  ⟨⟨[0,0,1,1,2,7,11,11],⟨[0,1],[]⟩⟩,[(3037,.height 4),(9286,.height 7),(54325,.vote 2 3),(8380,.vote 3 4),(7567,.vote 4 5),(9883,.vote 6 7),(166,.nested 2 3),(2829,.both 5 6),(4527,.nested 6 7)],0x10000000c534c1ad10000000af3ebb651000000097f2a73e100000008306b1b510000000852759c410000000712499b9100000007b1851fb1000000067d3bd51100000007806fafe10000000677f2f261000000050fbfb171000000052e943531000000045b454571000000057951e6d1000000045b468681000000035759d5d100000002ce711da10000000436e0201100000003e00cc6d100000002c2b30691000000022d9bc4e1000000022d9d060100000001104fea0100000003bbc1d7910000000364ee7e51000000024348c6b100000001b27d7c7100000001b27ebd8100000000add149a100000002602a6a91000000020953e8410000000104a3219100000000adc64d2100000000adc74e01000000000000000,0x752040000030892028e023098404911120200c0000000000,7⟩,
  ⟨⟨[0,0,1,1,2,7,11,13],⟨[0,1],[]⟩⟩,[(1199,.height 4),(1199,.height 5),(6417,.height 7),(9734,.vote 1 2),(53800,.vote 2 3),(5766,.vote 3 4),(3959,.vote 4 5),(16808,.vote 6 7),(1117,.both 6 7)],0x1000000087020c8010000000773edcb010000000678e77641000000057b87d1010000000647f59061000000054e1be3f100000005803a7221000000048407752100000006c705834100000005ed204341000000044f90ae41000000042d4236b1000000037a5e0f61000000044f90ae41000000037a5e0f61000000035f70834100000002ac8ba1610000000363db61c100000002823c38e10000000274c5159100000001bd2e4d2100000001bd2e4d210000000133f7592100000001b94284d100000001570b346100000000ab86836100000000ab86836100000000449cef2100000000cdd26e0100000000449b7a0100000000449b7a01000000000000000,0xd09820c8a80000030622828a09e8a0604f401e0c441450407a2181bd005e886060f401c0030000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,2,7,11,15],⟨[0,1],[]⟩⟩,[(894,.height 4),(894,.height 5),(894,.height 6),(3682,.height 7),(30747,.vote 2 3),(19573,.vote 3 4),(15801,.vote 4 5),(13139,.vote 5 6),(14376,.vote 6 7)],0x1000000080c0d0c010000000755f9b801000000069fe6640100000005e9d3100100000005d03f3601000000051a2be2010000000533bfbc01000000047dac680100000004cd7054010000000430f0da01000000039471600100000003ae053a01000000031185c001000000030e7d62010000000271fde801000000025b726c0100000001d886cc01000000026874800100000001c730520100000001bbea94010000000138fef4010000000138fef40100000000d2af8c010000000132ee38010000000099771c01000000007fe34201000000003327b4010000000099771c01000000003327b401000000003327b401000000000000000,0x8c74040000000009100000000d34c22410000001140000022442490800000200010000000060000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,0,1,1,2,7,11,18],⟨[0,1],[]⟩⟩,[(2513,.height 5),(2513,.height 6),(2513,.height 7),(30516,.vote 2 3),(30071,.vote 3 4),(18043,.vote 4 5),(9893,.vote 5 6),(3939,.vote 6 7)],0x100000009449e2301000000086cecda0100000007953b910100000006bd8a480100000006bd8a480100000005e5d8ff0100000005e5d8ff01000000050e27b601000000059df33c0100000004c641f30100000003ee90aa010000000436766d01000000035ec52401000000028713db0100000001f7485501000000023f2e180100000001af629201000000028713db01000000023f2e180100000001df51140100000001677ccf0100000000d7b14901000000008fcb86010000000316df6101000000028713db0100000001f7485501000000023f2e180100000001af62920100000000d7b14901000000008fcb860100000000d7b14901000000008fcb8601000000000000000,0xa66200011410039364224092000c00471404090010000180000000,7⟩,
  ⟨⟨[0,0,1,1,2,7,11,19],⟨[0,1],[]⟩⟩,[(2358,.height 5),(2358,.height 6),(2358,.height 7),(30278,.vote 2 3),(29347,.vote 3 4),(18378,.vote 4 5),(10852,.vote 5 6),(4071,.vote 6 7)],0x100000008b246c20100000007e7e33c01000000071d7fb60100000006531c300100000006531c30010000000588b8aa010000000588b8aa0100000004be5524010000000545422801000000047adea20100000003b07b1c0100000003f3f19e0100000003298e1801000000025f2a920100000001d83d8e01000000021bb410010000000194c70c01000000025f2a9201000000021bb4100100000001c1c0b8010000000151508a0100000000ca6386010000000086ed0401000000025f2a920100000001d83d8e01000000021bb410010000000194c70c0100000000ca6386010000000086ed040100000000ca6386010000000086ed0401000000000000000,0xccc4000018a0400d9e4219011a8204490062c0901120008000000180000000,8⟩,
  ⟨⟨[0,0,1,1,2,7,11,23],⟨[0,1],[]⟩⟩,[(1136,.height 5),(1136,.height 6),(2040,.height 7),(9047,.vote 1 2),(29580,.vote 2 3),(24183,.vote 3 4),(15629,.vote 4 5),(10488,.vote 5 6),(6761,.vote 6 7)],0x10000000580c488010000000505668001000000048a087801000000040eaa7001000000040eaa700100000003934c680100000003934c68010000000317ee60010000000372cc180100000002f76e1001000000027c100801000000029c905801000000022132500100000001bfb160010000000164d3a801000000018553f801000000012a76400100000001ac778001000000015199c801000000013e08040100000000e32a4c0100000000af1838010000000074bad00100000000e382300100000000c301e001000000006180f001000000004100a001000000004100a001000000000000000,0x48a5666300000000000a7657100808b0100431998a032808c900021140000940101000101000000000006000000000000000,9⟩,
  ⟨⟨[0,0,1,1,2,7,11,27],⟨[0,1],[]⟩⟩,[(1378,.height 5),(1378,.height 6),(1839,.height 7),(10502,.vote 1 2),(29164,.vote 2 3),(24909,.vote 3 4),(16595,.vote 4 5),(10066,.vote 5 6),(4172,.vote 6 7)],0x100000005c07b9101000000053d04c80100000004b98dff010000000436173601000000043617360100000003b2a06d0100000003b2a06d01000000032f29a401000000038b33a7010000000307bcde01000000028446150100000002abb2db0100000002283c120100000001b1f5c0010000000155ebbd01000000017d58830100000001214e8001000000018a645b010000000162f79501000000012e5a580100000000e6190781000000009dd7b70100000000693a7a01000000013b66300100000000ec8ca401000000004ed98c010000000076465201000000004ed98c01000000000000000,0xa8988000000001a614480301a604808000c6a04803480469000890241000890241020000001800000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,0,1,1,2,7,11,31],⟨[0,1],[]⟩⟩,[(622,.height 5),(622,.height 6),(2754,.height 7),(9960,.vote 1 2),(27449,.vote 2 3),(24358,.vote 3 4),(15785,.vote 4 5),(11548,.vote 5 6),(6901,.vote 6 7)],0x1000000056436f60100000004f1d4bc01000000047f728201000000040d104801000000040d104801000000039aae0e01000000039aae0e0100000003284bd4010000000388e264010000000316802a0100000002a41df00100000002b5e99a010000000243876001000000020e24620100000001ad8dd20100000001bf597c01000000015ec2ec0100000001a5f1940100000001455b040100000001455b040100000000e4c4740100000000ec60b201000000009d95cc01000000006ac5fc0100000000239754010000000023975401000000000000000,0x149220000000000064090012002240802000006320480924014920000a48000124009024000000000180000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,2,7,11,39],⟨[0,1],[]⟩⟩,[(2891,.height 6),(5396,.height 7),(36486,.vote 2 3),(28381,.vote 3 4),(24066,.vote 4 5),(84,.nested 2 3),(42,.successor 3),(2653,.both 4 5)],0x1000000084c895771000000075baac6e1000000064ddf8f110000000572b7f1c10000000506a50561000000041d53fbf100000004b6e1001100000003d6253231000000046b5cdf9100000003cbf9a691000000032b8eb92100000002d762e7910000000286814b5100000004e2e7bc6100000003b81e93b100000002cc507701000000024dba758100000002d75430b1000000028d924161000000019166c19100000001427e8721000000024da810e10000000134c2f801000000028bf0ced100000001977b1a6100000000f488190100000000a305660100000000a2f6af21000000000000000,0x2042000000080003090000000040000000080000000000,7⟩,
  ⟨⟨[0,0,1,1,2,7,11,47],⟨[0,1],[]⟩⟩,[(43,.height 6),(5756,.height 7),(41147,.vote 2 3),(24367,.vote 3 4),(25978,.vote 4 5),(2668,.vote 6 7),(40,.both 4 5)],0x10000000719d6f1810000000673d8440100000005cd8374810000000527dae9010000000525f45cc1000000048020c0410000000482abba4100000003dceda6410000000541a03701000000049cdc0a01000000035353b0010000000347e30c2100000002a960918100000002be8e8a8100000002176ae50100000002b72f8781000000021146628100000003d8e6e98100000003359e4701000000028f5f708100000001ebebbd01000000014e466a0100000001495c68010000000006259bc1000000000275e2010000000002750101000000000000000,0xc410060000000000000,7⟩,
  ⟨⟨[0,0,1,1,2,7,11,55],⟨[0,1],[]⟩⟩,[(3226,.height 6),(3226,.height 7),(33654,.vote 2 3),(28972,.vote 3 4),(26061,.vote 4 5),(4861,.vote 5 6)],0x100000007c243e3010000000709ac07010000000651142b0100000005987c4f0100000005c4bee001000000050c270401000000050c27040100000004538f280100000004afdb160100000003f7433a01000000033eab5e01000000039af74c0100000002e25f7001000000033eab5e0100000002674f880100000002674f880100000001cd7ba6010000000229c7940100000001cd7ba60100000001712fb8010000000114e3ca010000000114e3ca0100000000b897dc010000000114e3ca0100000000b897dc01000000000000000,0x82008a000a0180000000000030000000,8⟩,
  ⟨⟨[0,0,1,1,2,7,11,63],⟨[0,1],[]⟩⟩,[(240,.height 6),(5464,.height 7),(37811,.vote 2 3),(28390,.vote 3 4),(27202,.vote 4 5),(894,.vote 6 7)],0x100000006ba649e010000000617334601000000057401ee0100000004d0d0960100000004d0d09601000000042d9f3e01000000042d9f3e01000000038a6de60100000004d0d09601000000042d9f3e0100000002e73c8e0100000002e73c8e0100000002440b3601000000038a6de60100000002440b360100000002440b360100000001a0d9de0100000003a9f53001000000030da1a80100000002714e200100000001d4fa980100000001d4fa98010000000138a71001000000000dbba001000000000000000,0x40000000,8⟩,
  ⟨⟨[0,0,1,1,2,7,11,75],⟨[0,1],[]⟩⟩,[(21797,.height 7),(45332,.vote 2 3),(1374,.nested 2 3),(3541,.successor 3),(8161,.both 4 5),(15204,.both 5 6),(4591,.successor 6)],0x100000010d47ffd710000000f4d9da6f10000000f1c9149910000000cb13f1a710000000f9f98b6810000000e530f96310000000cdb5eb4510000000bb6ad6b710000000bd2f15fd10000000abbf3415100000008c6ae046100000009c161925100000007c9167b7100000008c6b56de100000007c92199b100000004dc28984100000003e18c0e810000000d212091910000000ba4a7f8a100000008bdbad811000000074141a82100000007414aec0100000003d88904010000000686f46eb100000004e5360a3100000002efea311100000001f5451c2100000001f54c85a1000000000000000,0x51800000000000000000,6⟩,
  ⟨⟨[0,0,1,1,2,7,11,79],⟨[0,1],[]⟩⟩,[(20727,.height 7),(49894,.vote 2 3),(2581,.successor 3),(7937,.both 4 5),(14787,.both 5 6),(4074,.successor 6)],0x10000000ff65608510000000e708b38e10000000eb05950810000000c55fa29910000000ec48bb2a10000000d7c973d110000000c951705d10000000b620ea4510000000b32f26ab10000000a0edd77b10000000886e1e9f1000000091af1f271000000078f517f710000000886e43111000000078f54ea2100000004b7c6c17100000003c3f49fe10000000e848caa910000000b4bf1873100000009792b6a6100000007088750a100000007088a298100000003b8e46e0100000004c2d6672100000001e787d28100000001e78a19a1000000000000000,0x60000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,0,1,1,2,7,11,91],⟨[0,1],[]⟩⟩,[(20667,.height 7),(44691,.vote 2 3),(9422,.vote 4 5),(700,.nested 2 3),(4729,.successor 3),(11910,.both 5 6),(7882,.successor 6)],0x1000000133436a7f100000011b937936100000011c02443610000000f2774f91100000010488d2ff10000000fa28183510000000dad6ce0310000000cf907fdf1000000100cf749c10000000e49fba0c10000000b6e66d9a10000000c6228122100000009869a9e010000000724fd888100000005b72798b100000005b73203e100000004495e0cc10000000cdc0c0ce10000000a9424d3a100000009868f56810000000724efbbb1000000044958690100000002db90460100000004495b3ae100000002db95e9c1000000000000000,0x4100000000,5⟩,
  ⟨⟨[0,0,1,1,2,7,11,95],⟨[0,1],[]⟩⟩,[(20003,.height 7),(47815,.vote 2 3),(8864,.vote 4 5),(4172,.successor 3),(11659,.both 5 6),(7487,.successor 6)],0x100000012977e599100000011160d373100000011568e30210000000ec63571410000000fbd7609d10000000f28bdf6110000000d652f80110000000ca77efff10000000f90be48e10000000dcbd093e10000000b30adfad10000000c144cb85100000009533a550100000006fe6cfd41000000059856865100000005985738f1000000043240d5e10000000cac7725b10000000a50d54ad100000009998f0b6100000006fe6c7251000000043241c40100000002cc2bd80100000002cc2ae9e1000000000000000,0x82000000000,5⟩,
  ⟨⟨[0,0,1,1,2,7,11,111],⟨[0,1],[]⟩⟩,[(17704,.height 7),(45112,.vote 2 3),(4903,.vote 5 6),(3045,.nested 0 1),(1136,.nested 2 3),(3522,.successor 3),(10374,.both 4 5),(8953,.both 5 6),(5250,.successor 6)],0x10000000f151c07410000000dcffff8910000000d44326c610000000bf21c4d710000000ca97737e10000000c976f98910000000aba041b510000000ab9fd49b10000000a1aa7340100000008dc090a8100000006f7a34f51000000079cfdc43100000006056e91410000000a1ab57011000000087e69b4b1000000052035a05100000003e19422a10000000ad6fa60f100000008d64c4c1100000005912d3931000000042ce8a461000000069752c13100000002c89fa401000000027d3c29c1000000000000000,0x1800400000000000000,5⟩,
  ⟨⟨[0,0,1,1,2,7,11,127],⟨[0,1],[]⟩⟩,[(22087,.height 7),(70753,.vote 2 3),(7159,.vote 5 6)],0x100000016373a2d0100000013bf50280100000012365b3b810000000f9c4e330100000012bee7498100000010692048010000001002b73d810000000d8acd388100000013bf50280100000011476623010000000d24642e010000000df13643010000000b12e333810000000c5792190100000009dfa8140100000009dfa814010000000767be0f010000000c5792190100000009dfa8140100000009dfa814010000000767be0f010000000767be0f0100000004efd40a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,2,7,13,2],⟨[0,1],[]⟩⟩,[(1443,.height 4),(1443,.height 5),(4016,.height 7),(50618,.vote 0 1),(4532,.vote 2 3),(13863,.vote 4 5),(9823,.vote 5 6),(12816,.vote 6 7),(51,.successor 3),(1392,.both 6 7)],0x1000000061203b7010000000577480e01000000059ab6310100000004d6b6410100000005b56c420100000004f457640100000005237af301000000045f78ba010000000481397d0100000003e392c201000000034300f5010000000366783c0100000002cbbedc0100000002e73eaa010000000254727a810000000201dd5b01000000018a96b001000000029359b60100000001f8a29f01000000012a366201000000012a366201000000009c00360100000002b8028e01000000026b4700010000000218b54e01000000023656710100000001ef77e20100000001c3388a01000000017391ea0100000001210038010000000144777f0100000000f7be3a0100000001133e080100000000ce71f381000000007bdcd401000000005296440100000000f7b51601000000005291b201000000005291b201000000000000000,0x17877a4f7979cbc4f4800001dc3b0c88c060000b0e000000000000001de93de4f39789d212482c01e8c008100003d8e0313014300201802000,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,0,1,1,2,7,13,3],⟨[0,1],[]⟩⟩,[(1203,.height 4),(1203,.height 5),(3983,.height 7),(26658,.vote 2 3),(20089,.vote 3 4),(17690,.vote 4 5),(11033,.vote 5 6),(16940,.vote 6 7),(43,.successor 3),(1160,.both 6 7)],0x100000007d38024810000000720611d01000000065c24010100000005ab7570010000000577ec528100000004c4cd4b0100000004ec194101000000043689c301000000046017c00100000003cf63c181000000033758f4010000000354cd620100000002c1a8ed0100000002ee2a6841000000024c1149c1000000020743590100000001919e290100000002655078c100000001d226984100000001260f6b4100000001260f6b4100000000a66977010000000339e85301000000026b661d0100000001d7f2b381000000019ce3e7010000000135bde58100000000f0e7d381000000010e5c418100000000ce6c8801000000011352dc8100000000ac09a04100000000673baf810000000044cb3b0100000000ce8236010000000044d612010000000044d61201000000000000000,0x638918000000000000000c00020000039d2772e1a01480e00700007000000f3938400600c008040200000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,2,7,13,5],⟨[0,1],[]⟩⟩,[(3345,.height 7),(7918,.vote 1 2),(23849,.vote 2 3),(24625,.vote 3 4),(16942,.vote 4 5),(9128,.vote 5 6),(10282,.vote 6 7),(750,.both 4 5),(1398,.both 5 6),(1763,.nested 6 7)],0x10000000498fc8d610000000437b54b0100000003d21ec781000000037526c64100000002fc823301000000029e626f6100000002f97f75010000000290574a810000000264817f21000000021a43262100000001e12548a100000001dbd3eaa100000001a5a6a30100000001bfba1831000000015ce00941000000012a679fa100000000e907ce410000000156b70d21000000011e05b2b100000000aacb5a2100000000aabd9071000000005a85d40100000001e03eb98100000001b089a2410000000162253b0100000001263ffa8100000000a450e2a1000000009615270100000000bb459c81000000007a9177410000000048190da10000000033fc264100000000ac32b521000000008a4b87c1000000002e1cda81000000002e11d2c1000000000000000,0xf3c0400f07e0001ddc339045060400000e0d2980c04a000000000e00f7bcc02901ef0a348702003de730018001073c00007bde19ef09e00603480f78474a61c080fb8703a530e0070081e7200400000001e7a4790440180038400000000800000000000000000000000000000000000000000000000000000000000000,11⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,0,1,1,2,7,13,7],⟨[0,1],[]⟩⟩,[(355,.height 4),(355,.height 5),(2799,.height 7),(4147,.vote 1 2),(21765,.vote 2 3),(23568,.vote 3 4),(18791,.vote 4 5),(13692,.vote 5 6),(14172,.vote 6 7),(13,.successor 3),(343,.both 6 7)],0x100000004aa583501000000044652bd0100000003df5f1da1000000037ccaf101000000036b60ce8100000003075b56810000000315d751a100000002b1d1d9a100000002ebe28bd10000000292052cd10000000238220581000000023f50668100000001e6e452e100000001c891cf21000000016d3794210000000181792021000000013046fe21000000014d66a9b100000000f38ad56100000000b69a3f6100000000b69a3f61000000008df9db6100000000b6e9a8210000000079ea6c2100000000473785b1000000003cf6c0c1000000005150f8b10000000032cc57b1000000001e887bb10000000014534761000000003cf0960100000000145032010000000014503201000000000000000,0xcf7dffdc279f9fdfefff78cf3f3fcffbfeffef8e79f3f3fbfffbc1d523aaa3545074a3d0400000c452640620293200000000000009cf9fbfff72673fff99243a982a1ff7ccc9b3fdb7eb32007ff80004e7cfefffb9cf9f9fcff3fdfffdf036db50f6db50eda86a103d4c15073efff5990e95b4f88209cfbffd7321cc8642074ac667c60c07c607a24010cefffd91990e041f0000009cf7ffece3aeb275d64d6432103c0607f8c93f4480ff4c9213f692000007820003c1000000207ffa2dcffff381008000000003f800000000000007ffa2673cffff3c080600000000001ff8000000000c00000000008000000000,37⟩,
  ⟨⟨[0,0,1,1,2,7,13,9],⟨[0,1],[]⟩⟩,[(8176,.height 7),(7859,.vote 1 2),(47053,.vote 2 3),(11099,.vote 3 4),(6050,.vote 4 5),(9207,.vote 6 7),(2068,.both 4 5),(3854,.both 5 6),(4633,.nested 6 7)],0x100000008be2751c100000007cfe33d81000000065614a6c100000005f35b15010000000719607d2100000005a77a8df1000000059567d6e100000004c8a76ee1000000052e6489c1000000047fa435c100000003a78f1f6100000003f3dcf4a100000003388810e100000003f6f2b801000000033870d4710000000266ef3c21000000021485f641000000036f1636a100000002d9f4df41000000019c4ae191000000019c33a52100000000cabb6a01000000038915202100000002e7be02a100000002fd93cb01000000027b5d85910000000193aab6a1000000013db387e1000000013d9c4b71000000007f0f224100000001dab1f721000000017d3baf01000000007f1a1741000000007f078081000000000000000,0x1da4020000041a022118016068088430030004000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,0,1,1,2,7,13,11],⟨[0,1],[]⟩⟩,[(908,.height 4),(908,.height 5),(6816,.height 7),(10955,.vote 1 2),(56624,.vote 2 3),(3487,.vote 3 4),(3182,.vote 4 5),(16274,.vote 6 7),(846,.both 6 7)],0x1000000082a48b981000000073352118100000006209844c1000000054564c1810000000736e0ec410000000548f39c41000000052b690a210000000451fcf44100000006f28c098100000006158fc581000000045b973d81000000045f261841000000038229d441000000045b973d81000000038229d44100000003a5be818100000002e64b7c410000000339ecdf61000000025cf1eec100000001c11396c100000001c11396c100000001592a06c10000000144ec7a810000000103cb387100000000b24e85110000000081e744710000000081e744710000000033f76ec1000000009bde58010000000033f4c8010000000033f4c801000000000000000,0x80ec3314191330000003c0d8a0b1209ea2818827a00fc86c20b1413e8a0604f4017a206043a00e800c000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,2,7,13,13],⟨[0,1],[]⟩⟩,[(3651,.height 7),(7680,.vote 1 2),(29628,.vote 2 3),(21823,.vote 3 4),(14317,.vote 4 5),(10588,.vote 5 6),(9851,.vote 6 7),(482,.both 4 5),(898,.both 5 6),(1080,.nested 6 7)],0x1000000051359b1a100000004a9e17f01000000043d43abc100000003d6f119c1000000039ac30bc1000000033351cc61000000036c5a39c100000002fe32ea0100000002f69581e1000000029beb0ee10000000244278121000000026061672100000002123acf0100000001f0a50e01000000019cb0b101000000018904d0a10000000143de3341000000013518c9610000000126eba3d100000000ce54370100000000ce54208100000000931d220100000000d65720c100000000b1be62010000000058e36901000000004a0f4a21000000001da3ef41000000006e995b610000000058d29441000000001d9b8a81000000001d9b7f41000000000000000,0x4a0cf4820000000000060ca72224120405a35309284910244000019739032383248260480c00200d9105252400003bcf3020d27100704062020018000100200000000000000000300000000000000000000000000000,11⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,0,1,1,2,7,13,15],⟨[0,1],[]⟩⟩,[(223,.height 4),(223,.height 5),(2968,.height 7),(8144,.vote 1 2),(28883,.vote 2 3),(21295,.vote 3 4),(14821,.vote 4 5),(11741,.vote 5 6),(11495,.vote 6 7),(208,.both 6 7)],0x100000004b0333601000000044e86540100000003ecd97201000000038b2c900100000003822b6d0100000003207e8b0100000003297fae0100000002c7d2cc01000000030b9ac00100000002b04f2b010000000255039601000000025d24c7010000000202b9240100000001cb1587010000000170a9e401000000019e6c6c01000000014a6216010000000139e41d0100000000de9aa40100000000b852d60100000000b852d601000000009ecda201000000004c9c44010000000026503e01000000001febc701000000000cc6d201000000002647ce01000000000cc29a01000000000cc29a01000000000000000,0x7ff9925833332671200000180000000019efbffec165a67944827efff82443cfcff3fefffde2356714a909fe7fdfffb0a0c3f9ff3ff3ff9ffdfffdeb46880fdfc00c00ce7dfdfff7081659e424904fefff22461fdffc80c6103e7f3feffdfff740d4c695427fbfff22087f3fcffbfffee1001e002013f3fcffbff7ffdd61b081a98e4b427fdfff90461ff7ffc81fe42e1c0ff3fe7fefffed0801e00400ff3ff3ffbfffb420400fef001fdf0000ec01dc018ff21380000007e0000fe0000000003fcc272000000003ffcc2600673fffffe4001ffff00000000000000000000000,40⟩,
  ⟨⟨[0,0,1,1,2,7,13,18],⟨[0,1],[]⟩⟩,[(1314,.height 5),(1314,.height 6),(1958,.height 7),(10278,.vote 1 2),(23405,.vote 2 3),(31335,.vote 3 4),(17024,.vote 4 5),(9612,.vote 5 6),(3761,.vote 6 7)],0x100000005c81f22010000000544ea440100000004c1b56601000000043e808801000000043e80880100000003bb4baa0100000003bb4baa01000000033816cc010000000395b3a40100000003127ec601000000028f49e80100000002b4e1ee010000000231ad100100000001c0e4fe0100000001634826010000000188e02c01000000012b43540100000001c1a36c01000000016406940100000000ea081c0100000000a80e7601000000007009a401000000019d88420100000001525836010000000107282a01000000012cc0300100000000e19024010000000070c81201000000004b300c01000000004b300c01000000000000000,0x69b64403240840d200010000045801240880001004001240a8060248100820000000000008400000000400000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,0,1,1,2,7,13,19],⟨[0,1],[]⟩⟩,[(1180,.height 5),(1180,.height 6),(2040,.height 7),(10176,.vote 1 2),(23320,.vote 2 3),(31147,.vote 3 4),(16830,.vote 4 5),(9847,.vote 5 6),(4281,.vote 6 7)],0x10000000599f1d801000000051c0f4801000000049e2cb80100000004204a280100000004204a280100000003a267980100000003a267980100000003248508010000000380a504010000000302c274010000000284dfe40100000002a6a278010000000228bfe80100000001c3782c01000000016758300100000001891ac401000000012cfac80100000001b40518010000000157e51c0100000000e64ff60100000000af1838010000000074bad001000000012fd7340100000000ec520c01000000010e14a00100000000ca8f7801000000006547bc0100000000438528010000000043852801000000000000000,0xd36c8806481081a4000040000095801240c801c00008028004902900c04981102104000000000000084000000000900000000000,8⟩,
  ⟨⟨[0,0,1,1,2,7,13,23],⟨[0,1],[]⟩⟩,[(319,.height 5),(319,.height 6),(2573,.height 7),(9199,.vote 1 2),(23367,.vote 2 3),(28538,.vote 3 4),(15956,.vote 4 5),(11929,.vote 5 6),(7799,.vote 6 7)],0x10000000473844f010000000417a63e0100000003bbc82d01000000035fea1c01000000035fea1c0100000003040c0b0100000003040c0b0100000002a82dfa0100000002faeb9e01000000029f0d8d0100000002432f7c01000000024c4fe90100000001f071d80100000001d5109101000000018252ed01000000018b735a010000000138b5b601000000015d376a01000000010a79c60100000000b7bc220100000000dcd7a50100000000933a6e01000000003fe2fb010000000036c28e01000000001b614701000000001240da01000000001240da01000000000000000,0x29cc31000648c80844600600800000195c003522324701810008008442c102c98c656162061d116561625b0b88186c26c2e14617051c1c3800000011003878470788be7800084c00000000000000cc000000000000000000000,15⟩,
  ⟨⟨[0,0,1,1,2,7,13,27],⟨[0,1],[2]⟩⟩,[(22149,.vote 1 2),(25971,.vote 2 3),(22647,.vote 3 4),(12919,.vote 4 5),(6732,.vote 5 6),(3036,.vote 6 7),(1087,.both 5 6),(2025,.both 6 7),(3434,.late 2 8)],0x10000000499ad3c0100000004376dde01000000036b4c4e710000000372ef2201000000032358962100000002f5e235e100000002db96903100000002a9de11a100000002b8a9bea100000002566a60a100000001f6742cd100000002316379e100000001d3b67041000000014d2eb2d10000000110940a51000000012d631c7100000000f50a9241000000013475a35100000001241e8b4100000000c2e35541000000007d319751000000005923e2a100000000f965e0b100000000c84ac8610000000042c2cd010000000042c52e61000000000000000,0x880000000004404080000084800804000000080000000010000000030611001114092820000032620000068d22c408291a04108900c4c0000000004e000000000000002,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,0,1,1,2,7,13,27],⟨[0,1,2],[3]⟩⟩,[(21043,.vote 1 2),(26300,.vote 2 3),(22944,.vote 3 4),(13342,.vote 4 5),(6751,.vote 5 6),(3352,.vote 6 7),(1045,.both 5 6),(1946,.both 6 7),(3277,.late 3 8)],0x1000000040565d8410000000342987c810000000349e2ea4100000002fdc01ba100000002d25dd48100000002b974be610000000289fae0210000000265262ec10000000239c3e7a100000001de34feb10000000216dae68100000001bd7e8ba1000000013c324f510000000102a0cc81000000011e4cf49100000000e8d308e10000000126379d810000000116cf037100000000b9ab38f10000000076553221000000005458404100000000efa605a100000000c075cae10000000040228861000000004030ba21000000000000000,0x2340000000000220202044008000604820401050010000001010000010000004000000000614910022281314100000,7⟩,
  ⟨⟨[0,0,1,1,2,7,13,27],⟨[0,1,2,3],[5]⟩⟩,[(7510,.vote 1 2),(35765,.vote 2 3),(21365,.vote 3 4),(13976,.vote 4 5),(6461,.vote 5 6),(3630,.vote 6 7),(1947,.both 5 6),(3628,.both 6 7),(5718,.late 5 8)],0x10000000654a4c22100000005b19c12410000000484bbdc01000000040d164f21000000050d74fe2100000004623c0c6100000003ec7f28810000000374d99ba1000000032d3e84d1000000033eec9b0100000002fb69a521000000020a67fd7100000001aa3d8d2100000001ddde7ef10000000185551e61000000025569918100000001e601d371000000013e0ea73100000000bb03e9c10000000086d95b810000000166f3dac10000000166dd92a10000000077a26761000000007798c3e1000000000000000,0x880020000032080004d0400000002,6⟩,
  ⟨⟨[0,0,1,1,2,7,13,27],⟨[0,1,2,3,5],[]⟩⟩,[(1527,.height 5),(1527,.height 6),(1527,.height 7),(28859,.vote 0 1),(24557,.vote 2 3),(17766,.vote 3 4),(15208,.vote 4 5),(7205,.vote 5 6),(1826,.vote 6 7)],0x1000000041881f80100000004067bb60100000003836b7701000000039571b9010000000312617a010000000369c1a40100000002e6b165010000000263a12601000000028f513b01000000020c40fc01000000018930bd010000000131d09301000000015d80a8010000000106207e0100000001b4e0d201000000015d80a80100000000da7069010000000083103f010000000057602a01000000015d80a8010000000106207e010000000057602a010000000057602a01000000000000000,0x30428807c300020841e00040340004001c00b041810a00006,9⟩,
  ⟨⟨[0,0,1,1,2,7,13,31],⟨[0,1],[2]⟩⟩,[(20216,.vote 1 2),(25393,.vote 2 3),(23301,.vote 3 4),(12800,.vote 4 5),(8343,.vote 5 6),(5127,.vote 6 7),(622,.both 5 6),(1158,.both 6 7),(3040,.late 2 8)],0x10000000431bda30100000003dac40301000000032626ef21000000032cd0c30100000002e9e1e88100000002c1a2dc8100000002a6ee4321000000027c3fd44100000002a37bf841000000024c82584100000001f6d78fa10000000213af9c8100000001c432710100000001774009210000000135d04d61000000014646a0e10000000107464801000000011b16e06100000001037c73c100000000bc752da100000000a3f7ece100000000708f21c10000000072850bc1000000002628048100000000263502c1000000000000000,0x20440000000000001101008002000084500080084400002000000020008008200000100000000000001832440002228112820000119988000000d1a45880805234840820000626000000000013000000000000000002,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,0,1,1,2,7,13,31],⟨[0,1,2],[3]⟩⟩,[(19787,.vote 1 2),(25993,.vote 2 3),(23126,.vote 3 4),(13400,.vote 4 5),(7834,.vote 5 6),(5285,.vote 6 7),(577,.both 5 6),(1076,.both 6 7),(2922,.late 3 8)],0x100000003b650dac10000000308b903e1000000030f1e1ec100000002cf71f98100000002a8c2d941000000028e7085a100000002657e2721000000025fdc53e100000002392d33a100000001e6ca73710000000201901d4100000001b4ea7761000000016d748151000000012dd71261000000013d2a7bd100000000ffd04b21000000011081f1c100000000f950385100000000b50a43c100000000a0b4c441000000006e278081000000006a73f5e10000000023814a2100000000237161a1000000000000000,0x4400000000000000128000800880010000018201002200822000004000000000000008000000100000000000000c20880000450208a0800000,8⟩,
  ⟨⟨[0,0,1,1,2,7,13,31],⟨[0,1,2,3],[5]⟩⟩,[(8635,.vote 1 2),(33893,.vote 2 3),(23307,.vote 3 4),(14339,.vote 4 5),(6713,.vote 5 6),(3111,.vote 6 7),(1725,.both 5 6),(3213,.both 6 7),(5065,.late 5 8)],0x1000000059b9290f1000000050b28fb81000000041079bad100000003a67e19010000000479c03af100000003e21568610000000379c97fd1000000030fcdde0100000002d06063f100000002d286d56100000002a43d490100000001cec5f5b100000001799957d100000001a74cd0d10000000158e1da810000000211539bd100000001ae9d7f610000000119ce82d100000000a5b7039100000000777c3721000000013dc8a3a10000000069e96c410000000069f5cb21000000000000000,0x400000000090400002500000000000002,6⟩,
  ⟨⟨[0,0,1,1,2,7,13,31],⟨[0,1,2,3,5],[]⟩⟩,[(763,.height 5),(763,.height 6),(2033,.height 7),(26080,.vote 0 1),(23721,.vote 2 3),(17832,.vote 3 4),(14972,.vote 4 5),(9137,.vote 5 6),(4699,.vote 6 7)],0x1000000037742ac01000000037742ac0100000003116fc70100000003116fc70100000002ab9ce20100000002fb9b66010000000295c88101000000022ff59c010000000245c9fd0100000001dff71801000000019e79f501000000014e7b710100000001644fd2010000000114514e01000000016ba2d201000000011ba44e0100000000c7fc4a0100000000ae7e690100000000745446010000000082fa4601000000002ba8c201000000002ba8c201000000000000000,0x80403c9800004201d00000441a4000414480800e00048100480084800400006,8⟩,
  ⟨⟨[0,0,1,1,2,7,13,39],⟨[0,1],[]⟩⟩,[(1831,.height 6),(3112,.height 7),(4416,.vote 1 2),(27924,.vote 2 3),(30876,.vote 3 4),(23264,.vote 4 5),(6570,.vote 5 6),(1706,.both 4 5),(300,.successor 5)],0x100000005e6e899a10000000555e698810000000492080e810000000433e2964100000003bb7603410000000331a0ca61000000037730d48100000002f98743c100000002a09bec210000000243ff6d2100000001f38e9641000000020f9cc82100000001bf2bf14100000002ebd085c1000000022bb3916100000001a6d4a101000000014c17de8100000001d41bac81000000018ad4c0c100000000b93eb841000000014c1f075100000000a0e7680100000001a32379a10000000105f461d1000000009d27ef010000000068c54a010000000068cb0441000000000000000,0x1802001802470000001080000700d64323870323800008000300000000000100000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,2,7,13,47],⟨[0,1],[]⟩⟩,[(1335,.height 6),(3058,.height 7),(11043,.vote 1 2),(30676,.vote 2 3),(28417,.vote 3 4),(21193,.vote 4 5),(3035,.vote 5 6),(1243,.both 4 5)],0x10000000510177631000000048fcb064100000003fd3293c1000000038f3226610000000356b8fde100000002dba6d7d10000000301d3fdc100000002895efca100000002ff1f8dd100000002a50043d100000001f0c1afd100000001db0df7f100000001838bd2e1000000029cf46a2100000001eb9552d100000001b7e58681000000013a363b8100000001d04555c1000000017e0229a100000000c492a9e1000000013a2a85d100000000aefaec0100000000beed7351000000004c63aa01000000004c5a4be1000000000000000,0x6022000000000384d200000b81ac080100000000000000010000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,0,1,1,2,7,13,55],⟨[0,1],[]⟩⟩,[(1475,.height 6),(2490,.height 7),(10865,.vote 1 2),(29398,.vote 2 3),(29416,.vote 3 4),(22092,.vote 4 5),(4264,.vote 5 6)],0x100000004c2cbb80100000004515b310100000003dfeaaa01000000036e7a2301000000036e7a230100000002fd099c0100000002fd099c01000000028b99150100000002b5cc4e0100000002445bc70100000001d2eb4001000000021a288e0100000001a8b80701000000022a097f010000000183cfc90100000001617ab901000000011b99518100000001ab6fd401000000016432860100000000d5b7ea0100000000d5b7ea01000000008e7a9c01000000007e99ab010000000054667201000000000000000,0x20100000000000c121010000b01513028260001000000000000004000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,2,7,13,63],⟨[0,1],[]⟩⟩,[(703,.height 6),(2954,.height 7),(11490,.vote 1 2),(29371,.vote 2 3),(30399,.vote 3 4),(22964,.vote 4 5),(2120,.vote 5 6)],0x1000000043e80880100000003d5dfdd01000000036d3f320100000003049e870100000003049e8701000000029bfddc01000000029bfddc0100000002335d310100000003049e8701000000029bfddc0100000001cabc860100000001cabc860100000001621bdb0100000002335d310100000001621bdb0100000001621bdb0100000000f97b300100000001fb16740100000001a692b60100000000fd8b3a0100000000fd8b3a0100000000a9077c01000000002839da01000000000000000,0x100008004000004104080002c0a060403000040000000000002000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,2,7,13,77],⟨[0,1],[]⟩⟩,[(9184,.height 7),(47056,.vote 2 3),(13331,.vote 3 4),(9679,.vote 4 5),(1820,.successor 2),(2649,.successor 3),(4029,.both 4 5),(7507,.both 5 6),(4745,.successor 6)],0x10000000b78b309710000000ae95469e100000008364ca54100000007cb276ec100000005dee4cad100000004f853e06100000006513e989100000005538959b100000004f00c257100000004dc6bbb710000000371e08f0100000003094e514100000002d5326db100000004d8ba1fd1000000033d45c96100000001f244de710000000176773fe100000005dcf1a7c100000004ddaf15610000000272ea0a010000000272dc0a6100000000fe006a01000000039c97749100000002e68ba72100000000f7879e0100000000f77c6b21000000000000000,0x6040000012292000000000,6⟩,
  ⟨⟨[0,0,1,1,2,7,13,79],⟨[0,1],[]⟩⟩,[(9182,.height 7),(47251,.vote 2 3),(13270,.vote 3 4),(9745,.vote 4 5),(1761,.successor 2),(2614,.successor 3),(4017,.both 4 5),(7484,.both 5 6),(4677,.successor 6)],0x10000000b7752b7210000000ae558b951000000084e95e8b100000007ccb6e9b100000005debe1cf100000004f8e52ac10000000656e0171100000005586e24b100000004efcfa05100000004d9357e510000000376212e21000000030b69632100000002d903067100000004d73611a1000000033dc54c3100000001f2f6eac10000000177921a810000000615eaea7100000004df8aa9d10000000276aa03e10000000276a8a9010000000101c7360100000002e44151e100000000f6c0cd2100000000f6bfb7a1000000000000000,0x6040000012292000000000,6⟩,
  ⟨⟨[0,0,1,1,2,7,13,95],⟨[0,1],[]⟩⟩,[(10372,.height 7),(56578,.vote 2 3),(9425,.vote 3 4),(11534,.vote 4 5),(2163,.successor 3),(6045,.both 5 6),(3882,.successor 6)],0x10000000d61bcb5c10000000c78a966210000000a8c4f317100000009b53e15c100000007f8c996e1000000070ded13e100000008966443510000000740b4fec1000000081230ef210000000727546c2100000005cd698bb10000000538340de100000004d5d49201000000045a17549100000002e6be596100000002e6baf891000000022d0f0b21000000072742f44100000005cd5813d100000003a05a37e1000000022d0a8a0100000001735c5c010000000173523721000000000000000,0x4080000000000000000,5⟩,
  ⟨⟨[0,0,1,1,2,7,13,111],⟨[0,1],[]⟩⟩,[(251,.height 0),(11554,.height 7),(67553,.vote 2 3),(3211,.vote 3 4),(11235,.vote 5 6),(335,.nested 2 3),(167,.successor 3),(5693,.both 4 5)],0x10000000ba654f9f10000000ab53db9810000000a946e3bd1000000097f605eb100000009e40d3b61000000089e420cb100000009112f6fb100000007e357fbd100000007d74c8bd100000007286d171100000005dff191b100000005e2c8d5110000000533e3692100000008ba42647100000006bd768db1000000051bdc030100000003d621c801000000069b1dabe100000005687f130100000002b1dff12100000004ef87c8e10000000295200c01000000015db2fb21000000000000000,0xc08100000000401000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,2,7,13,127],⟨[0,1],[]⟩⟩,[(11848,.height 7),(68667,.vote 2 3),(11647,.vote 4 5),(7838,.vote 5 6)],0x10000000ccb0352010000000b7809fa010000000b7809fa010000000a2510a2010000000be82997010000000a920a95010000000a95303f01000000094236e7010000000a97cac0010000000944d16801000000077f1df20100000007ef3d8f01000000069c443701000000069edeb801000000054be56001000000054be5600100000003f8ec080100000007f1d81001000000069edeb80100000003f8ec080100000003f8ec080100000002a5f2b001000000000000000,0x200000000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,0,1,1,2,7,15,2],⟨[0,1],[]⟩⟩,[(8415,.height 7),(42711,.vote 0 1),(14154,.vote 2 3),(9619,.vote 4 5),(3426,.vote 5 6),(8617,.vote 6 7),(171,.successor 3),(2499,.both 4 5),(4655,.both 5 6),(5733,.nested 6 7)],0x10000000805cd2d71000000074236fcb1000000074c3a6cb10000000693e29e810000000738c1d081000000067b27adb1000000069698796100000005f1d37a6100000005c7c5211100000004fa660e51000000042dfb42e10000000446e8835100000003925e946100000003cc09545100000002ff671ef10000000265e2f97100000001cc6b13e100000002ff594e31000000017fa67591000000017fb629110000000099771c0100000004b9be13710000000442e370b100000003e598add100000003cf049c510000000398e0830100000003152d23110000000294899e510000000219286e3100000002343c8df100000001cc6e2d0100000001ffa40051000000017fbd58f100000000e639337100000000997cdbe100000001cc69ef61000000009974754100000000998104e1000000000000000,0x300000018010,7⟩,
  ⟨⟨[0,0,1,1,2,7,15,3],⟨[0,1],[]⟩⟩,[(6355,.height 7),(27964,.vote 2 3),(20246,.vote 3 4),(16203,.vote 4 5),(7716,.vote 5 6),(11656,.vote 6 7),(129,.successor 3),(1887,.both 4 5),(3515,.both 5 6),(4329,.nested 6 7)],0x100000008a6b42c71000000080f92650100000006768dc8010000000656b0ff2100000005792327a100000004e9f1089100000005038950010000000487177b01000000041fa674d100000003c2794e91000000032b594bf1000000033fd2eeb100000002b778cd01000000032b65efb1000000024397ccb100000001cfa90a31000000015bc3616100000002437c2d910000000121c0e2d10000000121ccbdf10000000073edbc010000000557fffd0100000004130c532100000002e0433a9100000002b7608b0100000001f2c25e9100000001959939f100000001aa12dcb1000000015baf990100000001cf9dda210000000121c576b100000000add6b4310000000073e7e961000000015ba8cee10000000073dfc6410000000073e94261000000000000000,0x4480000000010000003600081803000e00000008000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,0,1,1,2,7,15,5],⟨[0,1],[]⟩⟩,[(3821,.height 7),(20722,.vote 2 3),(23092,.vote 3 4),(20551,.vote 4 5),(12691,.vote 5 6),(16218,.vote 6 7),(557,.both 4 5),(1038,.both 5 6),(1309,.nested 6 7)],0x1000000055b4f25d100000004ecd175410000000476c28601000000040fd6142100000003b64124e1000000034a1b2771000000038965248100000003196bb9a1000000031f209a5100000002c1be5a510000000271139701000000026d1fc651000000021ea3cc610000000214a0319100000001acb763a1000000019ce01da1000000014612c0410000000134049f1100000000d43337c100000000d42aa241000000008fbce001000000016033b601000000014125b421000000010293348100000000da7839a10000000079fe8701000000006f6d2c61000000008b112071000000005b03d9b1000000003587eda100000000269900410000000066ad38e100000000223b2be1000000002236e121000000000000000,0xfe7fc0fc19cfbfd9e7dffa7e7eff4feff9ff8e0286ee67421000001822000701a5300000000000003039ce670201c00000ff17e7f8807fe1ffc001ef79ccf00d209f795eba600f3e3e79cd1d298784107838800803ce7300080000fcff00003e79e738104f08307860000600000c00040000000000000000000000000000000000000000000000,21⟩,
  ⟨⟨[0,0,1,1,2,7,15,7],⟨[0,1],[]⟩⟩,[(3870,.height 7),(20965,.vote 2 3),(23258,.vote 3 4),(20699,.vote 4 5),(13460,.vote 5 6),(15246,.vote 6 7),(480,.both 4 5),(894,.both 5 6),(1127,.nested 6 7)],0x1000000057470e0810000000504b5c081000000046e35f94100000004253f808100000003d8188f41000000036a623b410000000390c48541000000032fe2b94100000003455b05c100000002e45debc1000000028e541561000000028aebfb410000000236c36941000000021da5842100000001b394494100000001b6735a21000000015b2025410000000130541c4100000000d7e43b8100000000d7ecc201000000009cf4aa010000000114782e8100000000bc1011410000000068fbc261000000005fe56b410000000077c5cf21000000004e5f9491000000002e0fb121000000002136d14100000000586b9d81000000001d77c8c1000000001d7c0c01000000000000000,0x1ff933ffc95a8743080000083000c915a000000000001fe0664381063000001ffc3e3aef327a214833ce4d7a69805f79cc9d1a5323840c706208fc0e664e00100001fe0f79cce060c73240e3992c4002000300046000000000000000000200000000000000000000000000000,20⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,0,1,1,2,7,15,9],⟨[0,1],[]⟩⟩,[(10717,.height 7),(55541,.vote 2 3),(4253,.vote 4 5),(19742,.vote 6 7),(1910,.both 4 5),(3559,.both 5 6),(4278,.nested 6 7)],0x10000000a13e904f1000000090be20ce1000000088afa66c10000000754f25b6100000008d77434810000000781825091000000078f3f11a10000000655086b4100000007f8486fc100000006fc500ac1000000057f9121f100000005bdd9540100000004b643b9c1000000057f843ee100000004b629f3a100000003fce6bb31000000035631246100000003849a1a01000000025b285841000000025b1729810000000170714a010000000343b0900100000002aeb6836100000002ccacb351000000024aaeb1f10000000174b192a10000000125549d61000000012549e02100000000754e9061000000016009fe0100000000755b8721000000007552efc1000000000000000,0x80ec046000003842c12038340c5043800160008204000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,2,7,15,11],⟨[0,1],[]⟩⟩,[(7488,.height 7),(11345,.vote 1 2),(53728,.vote 2 3),(1903,.vote 3 4),(2554,.vote 4 5),(19185,.vote 6 7),(744,.both 4 5),(1387,.both 5 6),(1667,.nested 6 7)],0x1000000075cd19b2100000006850556a100000005a297013100000004d56ccda10000000690c6ad4100000004e44f2d4100000004c95567c10000000407fc62e1000000064a8eef4100000005899c67410000000407b75741000000041699b6e1000000035120a901000000040786eab10000000350f72761000000036792c33100000002c7dcbc610000000231bf6ca100000001a8972bc100000001a87b8001000000014d148e01000000010b9da97100000000e4a424e1000000009140f1f10000000072522b11000000007240dfb1000000002db3a06100000000893616c1000000002dc14ee1000000002db37901000000000000000,0x68071873160cc2ee00000006ea0e62608c26087ea2c13105375006dd2198608c4c10ff30416045a803fe610581116a00594006000000000000400000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,0,1,1,2,7,15,13],⟨[0,1],[]⟩⟩,[(3192,.height 7),(8183,.vote 1 2),(28967,.vote 2 3),(21013,.vote 3 4),(14591,.vote 4 5),(10461,.vote 5 6),(12668,.vote 6 7),(181,.both 4 5),(338,.both 5 6),(406,.nested 6 7)],0x1000000048d2e955100000004317a3d4100000003d32b6ac1000000037a118d210000000363727f210000000308810731000000031c859ac100000002c07a13a100000002f1aa27d1000000029b84eed10000000246771a81000000025118571100000001ffa7dfe100000001bee7b891000000016b4ea4a10000000197fddf210000000149f3ea4100000000d726ce6100000000b5bfbac100000000b5a70841000000009f6a8c01000000004f2624c10000000042cfe3a10000000021683be1000000001bcc5471000000000b1ed2410000000021736ce1000000000b2a9761000000000b1e3e21000000000000000,0x1f3c0696c7399e608000000000000000fff8ab58e9726790904dff990c009dfffd6f75ce3d2cf14a027bfff32180067bfffe9bef5e71eb3803dfff64300b7ffffcdae63800000e3ffcffe32a8e9679048904f7f321880f7cfc3244001bfffc6b6b23d59c29409f7fe643000f7ffff9bb51c01200004e7dffebefff3ff8b9ab51ea70a4813f7f990c407eff9ff0cc311081effffdcd43802400003f7fffc7f7ffe7fff1e643803c401f7cfc2002001b9e000ce7f09c000000e7c0007fc0000000003cff09e400000003fe7fe130027ffffffe434003ffffc3c00000000000000000000000,41⟩,
  ⟨⟨[0,0,1,1,2,7,15,15],⟨[0,1],[2]⟩⟩,[(14735,.vote 2 3),(16144,.vote 3 4),(21648,.vote 4 5),(16872,.vote 5 6),(19084,.vote 6 7),(870,.both 4 5),(1621,.both 5 6),(1948,.nested 6 7),(7078,.late 2 8)],0x100000009ded3ba2100000009127e8f41000000074430d8810000000779d4398100000006a06f48c100000006448f27e1000000061bfb8cc100000005d6afede100000005d6f2c70100000005255607010000000478f641f100000004abe4d2210000000410dc942100000003c64db8310000000320cc9161000000030b42cc1100000002807a10210000000230c4f7210000000190705bc100000001906c278100000001258a7c01000000014085fde100000000a03d202100000000858b6951000000003565182100000000a056b581000000003572efe1000000003570d5c1000000000000000,0x8900000000000000000000000000000000d290a54820804c00000400003252294082009920000600046482510400400400403000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,0,1,1,2,7,15,15],⟨[0,1,2],[3]⟩⟩,[(16844,.vote 2 3),(16884,.vote 3 4),(20836,.vote 4 5),(16511,.vote 5 6),(18670,.vote 6 7),(718,.both 4 5),(1339,.both 5 6),(1609,.nested 6 7),(6589,.late 3 8)],0x1000000087d574c4100000006d36a300100000007014bb3810000000642578ce100000005ec9ee52100000005bfabbbe1000000057c996a21000000052cd1da2100000004ea21770100000004467c52510000000470934c6100000003db412561000000038841d35100000002ea535ba100000002ede4a7b10000000266037f6100000001f9b89161000000017553f54100000001752a7581000000011cf538010000000108c48a210000000084617d61000000006e4099a1000000002c190f610000000084795c01000000002c2f5ea1000000002c1a9ec1000000000000000,0x448000000000000000000000000000000006948124820801300000100000b6434852812200cc9000030003664304808022002002018000000,9⟩,
  ⟨⟨[0,0,1,1,2,7,15,15],⟨[0,1,2,3],[5]⟩⟩,[(34562,.vote 2 3),(22420,.vote 3 4),(14420,.vote 4 5),(6240,.vote 5 6),(6113,.vote 6 7),(1917,.both 4 5),(3571,.both 5 6),(4293,.nested 6 7),(6464,.late 5 8)],0x100000006a85b6681000000064459bf61000000045ca9ad2100000003d97003b100000005367be68100000004b355944100000003199caa3100000002c9338d3100000002b602e73100000002c2dcc69100000002d5e338c100000002fda0f841000000025cef9c61000000019abfbf31000000016e31e0610000000254c88761000000012e6fbb01000000012e797661000000007c39c20100000002c26e8c41000000016135f2c100000001265f37610000000075be5c6100000001613377210000000075b93a010000000075c10321000000000000000,0xc00400c0070008000100002240000402003090002,9⟩,
  ⟨⟨[0,0,1,1,2,7,15,15],⟨[0,1,2,3,5],[]⟩⟩,[(3220,.height 7),(45433,.vote 0 1),(18922,.vote 2 3),(7302,.vote 3 4),(11414,.vote 4 5),(5240,.vote 5 6),(3743,.vote 6 7),(926,.both 4 5),(1726,.both 5 6),(2075,.nested 6 7)],0x10000000322d823c100000002af366301000000025508e561000000029dad1fc1000000025b8be18100000001e052e361000000019eb121610000000162a306210000000198e3f0a1000000016f4e6e010000000181054831000000013208d30100000000d43834a100000000bbf26b41000000012752823100000000990f24610000000098ff6071000000004184760100000001557a098100000000aac10c01000000008e3dac010000000038e97f4100000000aabd8bc10000000038ee0d810000000038e170c1000000000000000,0x4000000900c484c85498484e068c3013091c00001048121100c925082,10⟩,
  ⟨⟨[0,0,1,1,2,7,15,18],⟨[0,1],[]⟩⟩,[(898,.height 5),(898,.height 6),(2250,.height 7),(10644,.vote 1 2),(22419,.vote 2 3),(30663,.vote 3 4),(16839,.vote 4 5),(9252,.vote 5 6),(6137,.vote 6 7)],0x10000000546b05e0100000004d2ee9401000000045f2cca0100000003eb6b000100000003eb6b00010000000377a936010000000377a936010000000303e76c01000000035df8100100000002ea3646010000000276747c01000000029025a201000000021c63d80100000001cf50660100000001753fc201000000018ef0e8010000000134e04401000000014194380100000000e1299a0100000000c11e7a010000000080befc01000000011a9ca20100000000e73a560100000000b3d80a0100000000cd893001000000009a26e401000000004d1372010000000033624c010000000033624c01000000000000000,0x20d95e0029204045480000080000086cac08d204a4007100002474500534909500194d2425100494800062000020000000084800000000424000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,0,1,1,2,7,15,19],⟨[0,1],[]⟩⟩,[(753,.height 5),(753,.height 6),(2473,.height 7),(10824,.vote 1 2),(22827,.vote 2 3),(30127,.vote 3 4),(16636,.vote 4 5),(9139,.vote 5 6),(6469,.vote 6 7)],0x10000000546a90b0100000004d4d1fa010000000462fae90100000003f123d80100000003f123d801000000037f4cc701000000037f4cc701000000030d75b6010000000369c1a40100000002f7ea93010000000286138201000000029b9ea5010000000229c7940100000001e9262b01000000018cda3d0100000001a26560010000000146197201000000013ffa100100000000e3ae220100000000d4426101000000008d81960100000000c1e43b010000000096cdf50100000000ac591801000000008142d2010000000040a16901000000002b164601000000002b164601000000000000000,0x1b57002920411440000080000091d8b005348129001c40002a392014d2425000ca69212800928000188000230000000021000000000048000000000000,8⟩,
  ⟨⟨[0,0,1,1,2,7,15,23],⟨[0,1],[2]⟩⟩,[(20893,.vote 1 2),(21319,.vote 2 3),(26299,.vote 3 4),(13923,.vote 4 5),(7921,.vote 5 6),(4976,.vote 6 7),(578,.both 5 6),(1198,.both 6 7),(2893,.late 2 8)],0x100000003fb31cf0100000003a86cd80100000002f55617610000000302e2ea0100000002c29ddfa1000000029c510881000000027c444941000000025aeaacc10000000286d467e100000002340f70e100000001e5068ce100000001f6c71a8100000001ab7a4981000000015e6f5861000000011fefda6100000001380478e100000000f7000f8100000000ecc3568100000000abea0f010000000094009261000000006606f0c1000000007fee424100000000796577410000000038f31f01000000002af22e010000000023811b41000000000000000,0xb80002000824000080000800000c8008c40948129007800320025102092884a401252000180000010000000001195c004000c190632102000032b3310012000c195c030ac418b8811b002198000800000010ce000080000000002,10⟩,
  ⟨⟨[0,0,1,1,2,7,15,23],⟨[0,1,2],[3]⟩⟩,[(20467,.vote 1 2),(21967,.vote 2 3),(26605,.vote 3 4),(13746,.vote 4 5),(7792,.vote 5 6),(5041,.vote 6 7),(508,.both 5 6),(1053,.both 6 7),(2821,.late 3 8)],0x10000000396953dc100000002e8a9457100000002f529ffc100000002b865faa100000002930d288100000002729ad45100000002519bd0410000000254cdd991000000022f75077100000001e207bdc100000001f1a1ea8100000001a77cf6210000000163c59ae10000000124e10531000000013a0bd52100000000f8f062e100000000e7f9645100000000a800dc210000000099f6849100000000699829210000000070732dd1000000006ab47ac100000000320f6e510000000025c010a1000000001f345981000000000000000,0x85c0000080021210000000000664012900a400610000083200234425000c8d10948024a400018800000c000000000232b800a0001832031908040000,8⟩,
  ⟨⟨[0,0,1,1,2,7,15,23],⟨[0,1,2,3],[5]⟩⟩,[(29775,.vote 2 3),(30062,.vote 3 4),(16302,.vote 4 5),(8112,.vote 5 6),(2796,.vote 6 7),(159,.successor 4),(2082,.both 5 6),(4318,.both 6 7),(6395,.late 5 8)],0x100000006de897121000000064fd0700100000005008605b1000000047f428b4100000005709caf2100000004d008f8c10000000450cf8d3100000003cf8c12c1000000038ce441e1000000036a896261000000033556e181000000024d314c6100000001dab4b461000000020d25f9e1000000019aadf98100000001ff9f6681000000013fbf780100000000bfe64461000000007fe8b8c100000001cd35bb4100000001b59cb74100000000cd602c01000000009adc8801000000007fe3a741000000000000000,0x212e000000000002000000180042500000300400002,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,0,1,1,2,7,15,23],⟨[0,1,2,3,5],[]⟩⟩,[(1638,.height 5),(1638,.height 6),(1638,.height 7),(21559,.vote 0 1),(27567,.vote 2 3),(23615,.vote 3 4),(14935,.vote 4 5),(5968,.vote 5 6),(1442,.vote 6 7)],0x10000000453e70c010000000453e70c0100000003c74fd60100000003c74fd601000000033ab8a001000000039872c401000000030bdb8e01000000027f44580100000002bef40e0100000002325cd80100000001a5c5a20100000001480b7e010000000176e8900100000001192e6c010000000176e8900100000000ea515a01000000008c973601000000005dba240100000001480b7e0100000001192e6c01000000008c973601000000005dba2401000000005dba2401000000000000000,0x89c002000800331280a028002,7⟩,
  ⟨⟨[0,0,1,1,2,7,15,27],⟨[0,1],[2]⟩⟩,[(21353,.vote 1 2),(25955,.vote 2 3),(22689,.vote 3 4),(12526,.vote 4 5),(8079,.vote 5 6),(5380,.vote 6 7),(375,.both 5 6),(699,.both 6 7),(2943,.late 2 8)],0x100000004243edc8100000003d00baf81000000031cbef7910000000327a5558100000002f128e18100000002ca32952100000002a1957e31000000027dab3c2100000002b5127f210000000260df5221000000020d7604d10000000221cc3b2100000001cf2ccd8100000001a0bee191000000015988743100000001637beb71000000011dbdc90100000000fba9366100000000b16980a100000000c212eef1000000008357ade10000000056195a91000000004525c3e100000000170e6d41000000001708e961000000000000000,0x8020000000000000120400200900000848100241021020101090080000010900881028810080400000000000018308800002281062810000000c910000001a6914800204d340801023304000c4800000000000980000000000000000002,10⟩,
  ⟨⟨[0,0,1,1,2,7,15,27],⟨[0,1,2],[3]⟩⟩,[(20170,.vote 1 2),(26044,.vote 2 3),(22623,.vote 3 4),(13356,.vote 4 5),(8367,.vote 5 6),(5753,.vote 6 7),(289,.both 5 6),(538,.both 6 7),(2859,.late 3 8)],0x100000003bb1b6d41000000030ddae3a10000000317838b4100000002e471596100000002be97bd8100000002963556c10000000272b481a100000002825fd301000000025c863721000000020b55d9f1000000021affdb8100000001ca6b122100000001a6ab1511000000015ee10a01000000016686d051000000011fde646100000000f4b98a3100000000aa935f8100000000c8582821000000008712444100000000423feca100000000353445610000000011b9dbe10000000011c08da1000000000000000,0x880000000000000000240800c5a405200448301400006090202223805111c01c028a0070040000a2803140e016281e00f00a0000300000000312000000100f15c90800000,11⟩,
  ⟨⟨[0,0,1,1,2,7,15,27],⟨[0,1,2,3],[5]⟩⟩,[(8332,.vote 1 2),(31112,.vote 2 3),(25662,.vote 3 4),(15682,.vote 4 5),(7950,.vote 5 6),(2602,.vote 6 7),(1493,.both 5 6),(2782,.both 6 7),(4385,.late 5 8)],0x100000004c8dd69a1000000045dd1414100000003677129a1000000030bb0145100000003cdf403a1000000035ca067210000000302584e9100000002a6973941000000026fad7bb1000000027d3ad7a1000000024974d4210000000190a615d10000000146e5ce41000000016e7ca191000000012a95fc610000000174b5bab100000000f3eadb11000000008f6fcd6100000000676cb6c100000001133e580100000001132eafe1000000005bbc8ee1000000005bb59221000000000000000,0x80000000000001101000000448208100000a00000000006,7⟩,
  ⟨⟨[0,0,1,1,2,7,15,27],⟨[0,1,2,3,5],[]⟩⟩,[(1832,.height 5),(1832,.height 6),(1832,.height 7),(66079,.vote 0 1),(19435,.vote 2 3),(7708,.vote 4 5),(1283,.vote 5 6)],0x100000003aa42d3010000000418476001000000037b09780100000003a345c301000000030607db0100000003e3dd680100000003469f8001000000029128ba210000000297e8f001000000020c23b00100000001cd3e2001000000015d6d2001000000016ee5c801000000010611d80100000001a34fc001000000010611d801000000009d3de8010000000068d3f00100000001a34fc001000000013a7bd0010000000068d3f0010000000068d3f001000000000000000,0x204220044220070102006,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,0,1,1,2,7,15,31],⟨[0,1],[5]⟩⟩,[(234,.height 5),(234,.height 6),(116,.height 7),(8076,.vote 0 1),(23458,.vote 2 3),(22550,.vote 3 4),(17158,.vote 4 5),(13958,.vote 5 6),(10449,.vote 6 7),(3766,.late 5 8)],0x100000005d2e838a100000005736595c10000000530d4aa0100000004b46050010000000423a7bc6100000003c42519810000000437ebf60100000003bb779c0100000003da64f2a1000000037ae24fc1000000033851640100000003051fd3c100000002c28ee80100000002ae794e010000000238b6d201000000023f68b00100000001c9a63401000000016eab300100000000f8e8b401000000014d31da0100000000de213c0100000000282b3401000000000d63bc01000000000d63bc01000000000000000,0x24000000007c3e0000008868e1c3c0078000001c00024a003f17eab8f1287c10f85f130fc03f80de00600e29007ca61fc05f8a70fe0c3f0bf8387f00ff01bc0007e201f00fc020831481000100000c901c000291000000000001148100000000012441c00001000000000000400000000000002,18⟩,
  ⟨⟨[0,0,1,1,2,7,15,31],⟨[0,1,5],[]⟩⟩,[(1395,.height 5),(1395,.height 6),(1395,.height 7),(52664,.vote 0 1),(19577,.vote 2 3),(5129,.vote 3 4),(11374,.vote 4 5),(5135,.vote 5 6),(1936,.vote 6 7)],0x1000000052512690100000004ad568e0100000003bdded80100000003bdded801000000034622fd01000000034622fd0100000002ce672201000000031e39b40100000002a67dd901000000022ec1fe010000000256ab470100000001deef6c010000000167339101000000011760ff01000000013f4a480100000000ef77b601000000013f4a480100000000c78e6d010000000077bbdb01000000004fd2920100000000ef77b601000000004fd29201000000004fd29201000000000000000,0x11000004002000001e016406000c,8⟩,
  ⟨⟨[0,0,1,1,2,7,15,39],⟨[0,1],[]⟩⟩,[(2091,.height 6),(3595,.height 7),(26953,.vote 2 3),(32527,.vote 3 4),(26001,.vote 4 5),(6585,.vote 5 6),(1948,.both 4 5),(301,.successor 5)],0x100000006c3456cc1000000061c7f4001000000053f36a30100000004cef2e681000000044b63098100000003acce324100000003f9db9f010000000367fc0981000000030606b7c1000000029b14c9c1000000023cd81d81000000025f41d8c10000000201052c81000000035d0e2f810000000281af7d4100000001e79aa90100000001812a4b8100000001c537728100000000d5e6778100000001812d8de100000000bc7bf40100000001de9e0cc1000000012b21f76100000000b378d3010000000077a5e2010000000077a87d81000000000000000,0x60a02618980008000100000e1ad86570e36b800040001800000000800000000000,9⟩,
  ⟨⟨[0,0,1,1,2,7,15,47],⟨[0,1],[]⟩⟩,[(1402,.height 6),(4755,.height 7),(31810,.vote 2 3),(29161,.vote 3 4),(29297,.vote 4 5),(2268,.vote 5 6),(1306,.both 4 5)],0x1000000070aba2aa10000000657d3e4810000000591b4348100000004f207584100000004b6b171410000000409494961000000043165c6810000000386bcadc1000000045aa765d100000003cfdd9cd100000002ba4a0ad100000002a37cbd21000000021b720341000000035159b83100000002791604110000000260aec10100000001b0878a01000000026df4cbc10000000152e33d4100000001b0874681000000011015520100000000c88e9bd10000000050391c01000000005038fa41000000000000000,0x1854800000000000e19a4000000000000000800000000000,7⟩,
  ⟨⟨[0,0,1,1,2,7,15,55],⟨[0,1],[]⟩⟩,[(978,.height 6),(2769,.height 7),(11434,.vote 1 2),(30076,.vote 2 3),(28845,.vote 3 4),(22878,.vote 4 5),(3020,.vote 5 6)],0x10000000467fca60100000003fcc8cd01000000039194f4010000000326611b010000000326611b0100000002bb2d420100000002bb2d4201000000024ff96901000000026bf47f010000000200c0a60100000001958ccd0100000001e4c59001000000017991b701000000022f45d40100000001766c0d01000000012a58f401000000010c019e81000000018c1bcf0100000000edaa490100000000edaa4901000000009e7186010000000053f142010000000037f62c01000000000000000,0x81000000000000c29081000058501844c0010000000000100000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,2,7,15,63],⟨[0,1],[]⟩⟩,[(258,.height 6),(3273,.height 7),(11852,.vote 1 2),(30408,.vote 2 3),(29654,.vote 3 4),(23813,.vote 4 5),(741,.vote 5 6)],0x10000000400fd7601000000039bf7a5010000000336f1d40100000002d1ec030100000002d1ec0301000000026ce63201000000026ce632010000000207e0610100000002d1ec0301000000026ce6320100000001a2da900100000001a2da9001000000013dd4bf010000000207e06101000000013dd4bf01000000013dd4bf0100000000d8ceee0100000001d434d7010000000118ec81010000000118ec810100000000bb485601000000000ec34c01000000000000000,0x1000040080000c100c0800016140c08180020000000000010000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,0,1,1,2,7,15,79],⟨[0,1],[]⟩⟩,[(8998,.height 7),(52270,.vote 2 3),(14260,.vote 3 4),(9787,.vote 4 5),(244,.vote 5 6),(1550,.successor 3),(3592,.both 4 5),(6692,.both 5 6),(2608,.successor 6)],0x10000000b667ff3c10000000a89db7d41000000089d6afe01000000081f30684100000005d38cf401000000050603da810000000641db460100000005e2a26d8100000004dac37b01000000046c714b0100000003bb0e36c1000000034cbaed81000000034cb8fe810000000497b4f6410000000340213fc10000000201c74f410000000193741c81000000050470680100000002dcd78e6100000002dcda1541000000016da384010000000295e99c0100000000dca2878100000000dca48d01000000000000000,0x3000000000481080000800000000,6⟩,
  ⟨⟨[0,0,1,1,2,7,15,95],⟨[0,1],[]⟩⟩,[(9044,.height 7),(47733,.vote 2 3),(14160,.vote 3 4),(14589,.vote 4 5),(3931,.vote 5 6),(1886,.successor 3),(5271,.both 5 6),(3385,.successor 6)],0x10000000cbac353410000000bedf8914100000009bc294581000000097c8d25410000000729817ec1000000065cb6bcc1000000074abdd98100000006f4f6a5e10000000709a38261000000063cd8c061000000050f38941100000004c32138c1000000046d5a052100000003cb7196b10000000287a6adb10000000287a214b100000001e5bd6461000000050f28bc7100000003297c1f3100000001e5b743010000000143cf82010000000143c6fd61000000000000000,0x410000020000000000,5⟩,
  ⟨⟨[0,0,1,1,2,7,15,111],⟨[0,1],[]⟩⟩,[(9724,.height 7),(52900,.vote 2 3),(11221,.vote 3 4),(7862,.vote 4 5),(12910,.vote 5 6),(169,.nested 0 1),(282,.nested 2 3),(141,.successor 3),(4792,.both 4 5)],0x10000000c6d22c5810000000b46d0fb0100000009bc84d30100000008fa26130100000008493058810000000740add58100000007a1d86f0100000006ad7f63010000000699535f8100000006062eea81000000053381b2c100000004f402ed810000000460d8b30100000007bfc8ac0100000005ac34e981000000044cb8ab01000000033a8cae0100000004994a4501000000024492270100000004277517c1000000022c69680100000001265aab01000000000000000,0x1004000000000800000000000000,6⟩,
  ⟨⟨[0,0,1,1,2,7,15,127],⟨[0,1],[]⟩⟩,[(9721,.height 7),(58479,.vote 2 3),(5566,.vote 3 4),(14275,.vote 4 5),(11960,.vote 5 6)],0x10000000cbaef1c010000000ba4d061010000000a66532d01000000099fd3bf0100000009c714930100000008b0f5d80100000008b0f5d801000000079ad71d0100000008b0f5d801000000079ad71d010000000684b862010000000684b86201000000056e99a701000000060dd8410100000004587aec0100000004587aec0100000003425c3101000000056e99a70100000003425c310100000003425c3101000000022c3d7601000000000000000,0x800000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,2,7,18],⟨[0,1],[]⟩⟩,[(2774,.height 5),(10220,.height 6),(34565,.vote 2 3),(48130,.vote 3 4),(1727,.vote 4 5),(2584,.both 3 4)],0x10000000bc69aed010000000a52d807010000000887cff281000000076e47f70100000005e4c9718100000004c0635f0100000005956c0f81000000047105fd01000000068a25c201000000060127ba81000000051310f8c100000003d59df20100000003864090010000000542ba490100000002e433130100000003863e56010000000248cb0801000000030ec46601000000027ae84781000000018cd185c100000000ee182601000000009ebac401000000009eb9a701000000000000000,0x1e34d52380038d6d348e0001000000,7⟩,
  ⟨⟨[0,0,1,1,2,7,19],⟨[0,1],[]⟩⟩,[(2503,.height 5),(10318,.height 6),(35016,.vote 2 3),(49182,.vote 3 4),(649,.vote 4 5),(2332,.both 3 4)],0x10000000b6c5c680100000009fd8c9901000000086ea5d0410000000751443d8100000005ced3f1c100000004a7a399810000000587376cc10000000460071481000000075671ec8100000005a9d16c4100000004d2f480e100000003b4752d01000000036cd8a801000000055bfc9a8100000002f9f87b81000000036ce46f01000000024e669401000000023cf2e0c1000000016615f56100000000d6d58f01000000008f390a01000000008f3eed81000000000000000,0x3c69aa4700071ada691c0002000000,7⟩,
  ⟨⟨[0,0,1,1,2,7,23],⟨[0,1],[]⟩⟩,[(1030,.height 5),(6201,.height 6),(14364,.vote 1 2),(32260,.vote 2 3),(41660,.vote 3 4),(3525,.vote 4 5),(959,.both 3 4)],0x1000000068f4607e100000005c0649ae100000004c7f57191000000041a90b821000000049dcb6cf10000000336e86cf100000003262a13310000000274bcd56100000004409c3f5100000003584f2781000000026bf98b5100000002a7942b0100000001d8b2be01000000034c491a2100000001e1651b6100000001d8a3b2c10000000162d2f60100000000934e52f1000000003aefe401000000003ae85e61000000000000000,0x1c6b64c22618a75348e000200000000,7⟩,
  ⟨⟨[0,0,1,1,2,7,27],⟨[0,1],[]⟩⟩,[(425,.height 5),(5570,.height 6),(17557,.vote 1 2),(36079,.vote 2 3),(39033,.vote 3 4),(1334,.vote 4 5)],0x10000000574771e0100000004c8f26d01000000041d6dbc010000000371e90b0100000002d28d2501000000022708740100000002c6645a01000000021adfa901000000041d6dbc010000000371e90b01000000021adfa901000000017b83c301000000016f5af801000000031ccb7e0100000001de13b20100000001de13b201000000013eb7cc0100000000247a61010000000018519601000000000000000,0xee481c69c0589a4c0004000000000,7⟩,
  ⟨⟨[0,0,1,1,2,7,31,2],⟨[0,1],[]⟩⟩,[(18594,.height 7),(38010,.vote 3 4),(25431,.vote 6 7),(6716,.wait 5 6 5),(11249,.nested 6 7)],0x1000000125f545a010000000ffae44b410000000f3f2761810000000d8b74f5c10000000e6aae11410000000ccd235bf10000000c1767be010000000a65e8b9410000000f31936ab10000000ccd235bf10000000a65e8b9410000000a87ec1fe100000008358209a100000009d9bdcbc10000000691289641000000069128964100000004ecddfb81000000041ac786c100000001a448c6010000000a29e87c0100000008979cd04100000006fa51ddc1000000070e24a6f100000005790e674100000008a07052b1000000070e24a6f100000005790e6741000000059b11cde1000000041acc1aa1000000041abf16c1000000027672a741000000027672a74100000001a44c6f8100000001a456d901000000000000000,0x2000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,0,1,1,2,7,31,3],⟨[0,1],[]⟩⟩,[(15431,.height 7),(7457,.vote 2 3),(39867,.vote 3 4),(22300,.vote 6 7),(5175,.wait 5 6 5),(9346,.nested 6 7),(423,.slope 5 6)],0x10000000f8b2547810000000e14824c010000000ca32f2d810000000b3856e0d10000000bdd5853510000000a84e1c92100000009f1923c410000000888d289e10000000cea396ba10000000b739670210000000888d289e1000000089cf8f17100000006ae872c1100000008290c24810000000570b3fb810000000570b3fb81000000041487e70100000003665a5551000000015c2fbe01000000075effe32100000005c797e8d100000005c23ab0210000000474434fe10000000602d778210000000474434fe1000000048869b77100000003480fd1110000000366650b81000000020a3ca081000000020a3ca081000000015c286b01000000015c188641000000000000000,0x20000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,2,7,31,5],⟨[0,1],[]⟩⟩,[(10790,.height 7),(21576,.vote 2 3),(38264,.vote 3 4),(18816,.vote 6 7),(2520,.wait 5 6 5),(6567,.nested 6 7),(1467,.slope 5 6)],0x10000000ab2396b81000000097d851981000000093827d6c100000007c95bda8100000007ed881091000000069ff309c1000000071142ca8100000005b459344100000008cf030701000000079a4eb50100000005b4593441000000054e30b261000000044f382ea100000005a9ac554100000003c675f0c100000003c675f0c100000002d4dabe81000000025c21c38100000000f1a45a0100000004f8c441c10000000402ca728100000003c3838f8100000002df6c264100000002df6c264100000001f31d4da1000000025bed1a41000000016a5b0fc1000000016a5b0fc100000000f1920a8100000000f1a9dc01000000000000000,0x4004080000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,2,7,31,7],⟨[0,1],[]⟩⟩,[(10949,.height 7),(24697,.vote 2 3),(38561,.vote 3 4),(15015,.vote 6 7),(1821,.wait 5 6 5),(6685,.nested 6 7),(2272,.slope 5 6)],0x10000000ad1894ae10000000998486be100000008ddde42b100000007dcc24af100000007930c2c51000000065102b1a1000000066b5c84b10000000566cf4bd100000008e99a676100000007b05988610000000566cf4bd100000004fd67ff9100000003f8dac6b100000005b7d228c100000003cfe3454100000003cfe3454100000002dbebd3810000000261f4dc7100000000f3fcf001000000040cce8af1000000028ad92e21000000028ad92e210000000196e321010000000261dce0c1000000016deaed41000000016deaed4100000000f3f1f38100000000f3fa26c1000000000000000,0x80020400000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,2,7,31,9],⟨[0,1],[]⟩⟩,[(11803,.height 7),(49286,.vote 2 3),(18131,.vote 3 4),(8984,.vote 6 7),(8,.successor 4),(216,.both 5 6),(7256,.nested 6 7),(4315,.slope 5 6)],0x10000000af9672b0100000009a77cd20100000008c354f5810000000758b872c100000007be5155c10000000638e2a9810000000638e2354100000004b3fb31c1000000083fa408c100000006ee2edfc1000000044b448dc100000004b22842c1000000032db586c100000005b1497f810000000410b8df8100000003a8023b81000000030c898501000000028a71d7c100000001042e720100000003ad98020100000002aa408ec100000002aa401a8100000001a770500100000001a59d610100000000a341de01000000018644c28100000001042ca10100000001042ca101000000000000000,0x18008002001003001000000,6⟩,
  ⟨⟨[0,0,1,1,2,7,31,11],⟨[0,1],[]⟩⟩,[(1887,.height 5),(9460,.height 7),(32543,.vote 2 3),(37511,.vote 3 4),(11026,.vote 6 7),(5241,.nested 6 7),(2332,.slope 5 6)],0x10000000a701a3a41000000092b76514100000008c8fd93c10000000769fc182100000007c91a600100000006b671e001000000066b78c281000000054c516841000000088d430cc100000007489f23c10000000501584ac1000000054c51684100000003e230f081000000055d8a964100000003c5ac8641000000037ab368c100000002d440ef81000000025b88650100000000f169c20100000003697fb901000000027814224100000002781422410000000186a88b81000000016a24214100000000f16d6b8100000000f169c201000000000000000,0x4010000004000000000010000000,6⟩,
  ⟨⟨[0,0,1,1,2,7,31,13],⟨[0,1],[]⟩⟩,[(8195,.height 7),(30805,.vote 2 3),(38113,.vote 3 4),(14741,.vote 6 7),(50,.successor 4),(1374,.both 5 6),(4997,.nested 6 7),(1724,.slope 5 6)],0x100000007b4fb750100000006c917460100000006924a50e1000000058c76f07100000005b66b777100000004bb0989810000000514679c11000000040a85bbb10000000635d1db81000000054cca188100000003bd51543100000003b789ff7100000002f80758f10000000402870ea100000002dc038ca1000000028ecf252100000002250b424100000001c98c5df100000000b6fdb4010000000293ec06e100000001e5890081000000012e8977c10000000112894aa100000000b70fda4100000000b70c30c1000000000000000,0x80000000000208101000002000008000000000,6⟩,
  ⟨⟨[0,0,1,1,2,7,31,15],⟨[0,1],[]⟩⟩,[(8380,.height 7),(30166,.vote 2 3),(39499,.vote 3 4),(13780,.vote 6 7),(48,.successor 4),(1308,.both 5 6),(5017,.nested 6 7),(1803,.slope 5 6)],0x100000007ebf376c100000006fad2f2c100000006b3ad2c8100000005b425c9c100000005c5ec1e2100000004d11a4de100000004e30c02a1000000041b4d28210000000663762b41000000057514c74100000003ce0a1aa100000003c889d52100000003038b1d610000000424b1440100000002f473860100000002a7307881000000023873430100000001d5eed1e100000000c06eb20100000001dc3bdac10000000124b1290100000001135ec90100000000b795df0100000000b7838f81000000000000000,0x200040000004004080000080000020000000000,6⟩,
  ⟨⟨[0,0,1,1,2,7,31,18],⟨[0,1],[]⟩⟩,[(4437,.height 5),(14863,.height 7),(12709,.vote 2 3),(42726,.vote 3 4),(3343,.vote 6 7),(5951,.nested 2 3),(5544,.both 3 4),(7781,.nested 6 7),(2645,.slope 5 6)],0x10000000e80b0ba610000000c8313e9a10000000a7aaca92100000008dee140610000000cd04a3a810000000aedcd8321000000090446824100000007865f0ec1000000106a46fb710000000de09015810000000939711b410000000b21abc32100000006f1c679410000000619b9d92100000004847e1521000000060606a34100000004848025e100000003f516960100000001953c3c010000000ac6c0fc8100000008c925e28100000004c89d50410000000676b643210000000337d974e1000000025fd0f6410000000195313f8100000001953c3c01000000000000000,0xc010800000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,0,1,1,2,7,31,19],⟨[0,1],[]⟩⟩,[(4220,.height 5),(14373,.height 7),(13997,.vote 2 3),(42570,.vote 3 4),(3633,.vote 6 7),(5723,.nested 2 3),(5332,.both 3 4),(7546,.nested 6 7),(2607,.slope 5 6)],0x10000000e0b4ca9010000000c204896410000000a2ba721c1000000089ea2caa10000000c6a7d78c10000000a9992c18100000008bfa838c1000000074f7822010000000fc505db410000000d82a4904100000008f91a63810000000ac9e8f34100000006bf36bf8100000005f306fc41000000046c64f94100000005e5ee83c1000000046c6a124100000003d09c35010000000186a4e20100000008771c58c10000000499bd02c10000000635fa4d4100000003160925410000000249e3940100000001868ee9010000000186a4e201000000000000000,0x6010800000000000,5⟩,
  ⟨⟨[0,0,1,1,2,7,31,23],⟨[0,1],[]⟩⟩,[(4211,.height 5),(11066,.height 7),(23570,.vote 2 3),(49298,.vote 3 4),(5001,.vote 6 7),(5514,.nested 6 7),(1340,.slope 5 6)],0x10000000da8c1ad810000000bf3ad96810000000b474aba810000000977be84010000000ab2c248b10000000902ccc58100000008f525e601000000074011cf010000000bc34159010000000a0e2d4201000000079c182881000000076232fdc100000005d48f564100000006d471518100000004a7ea9d8100000004f6cb7c8100000003b917b301000000031a260081000000013db0200100000003e307c88100000002ba57064100000001dc932c81000000013db77301000000013da17a01000000000000000,0x601080000000000,5⟩,
  ⟨⟨[0,0,1,1,2,7,31,27],⟨[0,1],[]⟩⟩,[(970,.height 5),(9298,.height 6),(5134,.height 7),(24857,.vote 2 3),(48113,.vote 3 4),(615,.vote 6 7),(5354,.nested 2 3),(1496,.both 3 4),(4164,.slope 5 6)],0x10000000b77a6e50100000009e54abe8100000008600d6481000000072cc0c3c10000000a7ca42cd10000000895be46010000000677a13b0100000004ecebfc810000000a39932181000000087f8f4a810000000465c4608100000006d2d72981000000038393bf8100000004f50ac68100000003cf46fc8100000003481f608100000002f8d1498100000002de6cb2010000000125c5140100000003c25cbf01000000011da500010000000125c514010000000125c51401000000000000000,0x180000000000000,5⟩,
  ⟨⟨[0,0,1,1,2,7,31,31],⟨[0,1],[]⟩⟩,[(1158,.height 5),(8076,.height 6),(4617,.height 7),(25906,.vote 2 3),(50469,.vote 3 4),(1698,.vote 6 7),(4617,.nested 2 3),(3459,.slope 5 6)],0x10000000abbc31fc100000009508159810000000806458e0100000006fe15b8010000000a172e8e41000000083857da61000000069b8d1c01000000050f455b0100000008ab6373c1000000074021ad81000000040715850100000006598126810000000382fd9a0100000004edb60c0100000003e586360100000002dd56600100000002dd566001000000029477970100000001082fd6010000000129bf250100000001082fd60100000001082fd601000000000000000,0x3000000000000000,5⟩,
  ⟨⟨[0,0,1,1,2,7,31,39],⟨[0,1],[]⟩⟩,[(4982,.height 6),(4982,.height 7),(35132,.vote 2 3),(46012,.vote 3 4),(8891,.vote 6 7)],0x10000000a942fe60100000009771d6201000000085a0ade01000000073cf85a01000000073cf85a01000000061fe5d601000000061fe5d6010000000502d35201000000085a0ade01000000073cf85a010000000502d352010000000502d3520100000003e5c0ce0100000006ae6f180100000004744a100100000004744a10010000000357378c0100000001ab9bc601000000011d12840100000002c8ae4a0100000001ab9bc60100000001ab9bc601000000011d128401000000000000000,0x1e00000040000000850084000000000800000000000000,7⟩,
  ⟨⟨[0,0,1,1,2,7,31,47],⟨[0,1],[]⟩⟩,[(3743,.height 6),(3743,.height 7),(30528,.vote 2 3),(42617,.vote 3 4),(18235,.vote 4 5),(1133,.vote 6 7)],0x100000007f2ac7701000000071c7f5d010000000646524301000000057025290100000005702529010000000499f80f010000000499f80f0100000003c3caf5010000000646524301000000057025290100000003c3caf50100000003c0831d0100000002ea560301000000042509fa01000000030ac05a01000000031e3d5d810000000248104381000000014143a70100000000d62d1a01000000014143a70100000000d62d1a01000000000000000,0x20000001010844000000100000,7⟩,
  ⟨⟨[0,0,1,1,2,7,31,55],⟨[0,1],[]⟩⟩,[(6950,.height 6),(6950,.height 7),(26633,.vote 2 3),(55314,.vote 3 4),(4154,.vote 6 7)],0x10000000ec1fb16010000000d344c72010000000ba69dce010000000a18ef2a010000000a18ef2a01000000088b408601000000088b40860100000006fd91e2010000000b7d79940100000009efcaf00100000006fd91e20100000006fd91e201000000056fe33e01000000093d85bb010000000622287301000000061b4d1401000000049479cf01000000025485f601000000018daea401000000025485f601000000018daea401000000000000000,0x800000000,5⟩,
  ⟨⟨[0,0,1,1,2,7,31,63],⟨[0,1],[]⟩⟩,[(6428,.height 6),(6428,.height 7),(26223,.vote 2 3),(50716,.vote 3 4),(3777,.vote 6 7),(6428,.nested 2 3)],0x10000000c4e92a1810000000b0cbc7e8100000008fad4fa0100000007e6f8dc010000000c086f4f010000000a25ae1a8100000007e6f8dc01000000067728b401000000096ef25181000000082d1c2e810000000507588c010000000842ece6010000000507588c01000000071940108100000005a96fe88100000004399fc08100000004399fc0810000000227b83c01000000016fd02801000000016fd02801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,2,7,31,95],⟨[0,1],[]⟩⟩,[(14350,.height 7),(16589,.vote 2 3),(62162,.vote 3 4),(5895,.wait 5 6 5),(1004,.slope 5 6)],0x10000000c3e7a66210000000aa3ebdc210000000a579b9b8100000008ae9c5c510000000a9420e42100000008f9925a2100000008f9925a21000000076ed5bf410000000a9420e42100000008f9925a21000000076ed5bf4100000007bf6930410000000634ac956100000005c46e4f01000000041a14cd01000000041a14cd010000000344e80c01000000061765a55100000003351d140100000001aa677041000000000000000,0x2001001000000000000000,5⟩,
  ⟨⟨[0,0,1,1,2,7,31,127],⟨[0,1],[]⟩⟩,[(15195,.height 7),(21820,.vote 2 3),(62985,.vote 3 4)],0x100000010fb530a010000000f489789010000000d95dc08010000000be32087010000000be32087010000000a306506010000000a30650601000000087da985010000000d95dc08010000000be3208701000000087da98501000000087da9850100000006caee04010000000a3065060100000006caee040100000006caee0401000000051832830100000005183283010000000365770201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,2,7,39],⟨[0,1],[]⟩⟩,[(9969,.height 6),(25550,.vote 2 3),(28236,.vote 3 4),(22421,.vote 4 5),(1163,.successor 2),(3791,.both 3 4),(7063,.both 4 5),(1807,.successor 5)],0x10000000a24023bd1000000091936f02100000005e1ff6e51000000065ea4d80100000004d3ac4591000000041878377100000003da2babf100000003a410d6810000000597b8eba100000005015d80d100000003a40eed210000000246c3f7b100000001d25aad6100000005b10f61d1000000036ae26131000000036adffd7100000001d3088c0100000002ba9d5be100000000e8dfc1c100000000e8ddd861000000000000000,0x420000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,0,1,1,2,7,47],⟨[0,1],[]⟩⟩,[(12,.height 0),(8427,.height 6),(23805,.vote 2 3),(35045,.vote 3 4),(21492,.vote 4 5),(1397,.nested 0 1),(1758,.successor 2),(4912,.both 4 5),(3154,.successor 5)],0x10000000a04810e8100000008d6c3f301000000054d8f1e01000000067b510f01000000057fff3f0100000004b6de3901000000041fe48e01000000041fec5901000000041ffa2d01000000038919e881000000025b60b281000000025b6b550100000001c487a30100000004b6e6040100000002f24f9d0100000001c495d101000000012db93601000000012db9ae01000000000000000,0x4840010000,6⟩,
  ⟨⟨[0,0,1,1,2,7,55],⟨[0,1],[]⟩⟩,[(9236,.height 6),(34589,.vote 2 3),(29387,.vote 3 4),(16022,.vote 4 5),(1926,.successor 1),(5383,.both 3 4),(3457,.successor 4)],0x1000000099984cae1000000086578ede10000000675623f1100000005d019e12100000004856362b100000003e0117d6100000003e00cb9b1000000033abad46100000007a95a57710000000675533e21000000044e3a0e1100000002955aa40100000001f003fb010000000561d65721000000025e426661000000033aaae6b1000000014aad5201000000014aa83361000000000000000,0x41001a20c00400,7⟩,
  ⟨⟨[0,0,1,1,2,7,63],⟨[0,1],[]⟩⟩,[(9460,.height 6),(35668,.vote 2 3),(39718,.vote 3 4),(15154,.vote 4 5)],0x10000000a928718010000000983dffc01000000087538e001000000076691c401000000076691c4010000000657eaa8010000000657eaa8010000000549438c01000000076691c4010000000657eaa801000000043a9c7001000000043a9c7001000000032bf554010000000549438c01000000032bf55401000000032bf55401000000021d4e3801000000000000000,0x80000,6⟩,
  ⟨⟨[0,0,1,1,2,9,2],⟨[0,1],[]⟩⟩,[(5994,.height 4),(8392,.height 5),(5994,.height 6),(485,.vote 1 2),(47630,.vote 2 3),(24311,.vote 5 6),(4796,.nested 2 3),(2398,.successor 3)],0x10000000e3f1458010000000cba6049810000000a7eac1601000000087c33fc010000000c3883a8810000000a0c6e7b01000000087c33fc0100000006b2e5ac010000000a9596c9010000000960e9ca01000000055beaf00100000006b2f7fb810000000404f0340100000007e982e24100000006077e470100000004b06d9201000000035972d60100000003598525810000000156fabc010000000837ac0a01000000075e755981000000047743c80100000006077e4701000000035972d6010000000539abd90100000004b07c38010000000202781a0100000003598525810000000156fabc0100000003598525810000000156fabc010000000157096201000000000000000,0x18000082503001280180000000,6⟩,
  ⟨⟨[0,0,1,1,2,9,3],⟨[0,1],[]⟩⟩,[(5877,.height 4),(8227,.height 5),(6078,.height 6),(848,.vote 1 2),(48349,.vote 2 3),(23570,.vote 5 6),(4701,.nested 2 3),(2351,.successor 3)],0x10000000e2b78d0010000000ca8a086610000000a726fc301000000087444bc010000000c4099aa6100000009fc7d0f41000000087438870100000006ae1add810000000a8e8edbc1000000095a2cef81000000055ddcfc0100000006ae0d21e10000000407cca00100000007e183c3c100000005fa77ed4100000004ad1f9f810000000357169681000000035708dae1000000015bc9340100000007397bb6610000000460e9200100000005e92173410000000348a3db810000000498ecb98100000001f865fa010000000348961fe100000001503a38010000000348a86f61000000015048de0100000001503de181000000000000000,0x1800020940c004c00c000000,6⟩,
  ⟨⟨[0,0,1,1,2,9,5],⟨[0,1],[]⟩⟩,[(4313,.height 4),(4313,.height 5),(4313,.height 6),(7855,.vote 1 2),(52786,.vote 2 3),(5051,.vote 3 4),(21369,.vote 5 6)],0x10000000ada0da401000000098fe69901000000078d33e70100000006ab8677010000000696693101000000054d5ae901000000061b03d60100000004d1f58e0100000006bf8afa0100000005c8c0440100000003db2ad801000000035fc57d0100000002e460220100000004569033010000000336a3b4010000000336a3b4010000000268fac701000000017230110100000000f6cab601000000045690330100000003c72655010000000336a3b4010000000268fac701000000017230110100000000f6cab601000000017230110100000000f6cab601000000000000000,0x180000c00c0200008000000000,6⟩,
  ⟨⟨[0,0,1,1,2,9,7],⟨[0,1],[]⟩⟩,[(3997,.height 4),(3997,.height 5),(4211,.height 6),(9643,.vote 1 2),(52836,.vote 2 3),(7018,.vote 3 4),(18298,.vote 5 6)],0x10000000a7a358201000000091d056b01000000074d7a6d010000000662a53d010000000645b60301000000050ea4390100000005cd3bba01000000049629f0010000000671f3b20100000005871e820100000003b1742201000000033f193b0100000002c69ef2010000000429ee6b010000000310d116010000000335ea2801000000024b14f80100000001696edb0100000000f0f492010000000392d73801000000023bc68301000000015710b50100000000e4b5ce0100000000e4b5ce01000000000000000,0x20060000060230100800600000000000,6⟩,
  ⟨⟨[0,0,1,1,2,9,9],⟨[0,1],[]⟩⟩,[(11080,.height 4),(11080,.height 5),(11080,.height 6),(50038,.vote 2 3),(5641,.vote 5 6),(11080,.nested 2 3)],0x100000014c21b608100000011d13a8f810000000e9119a8810000000c1718f88100000015afdba281000000135d7afd810000000e9119a8810000000c1718f8810000000ee059be810000000cb599248100000007231798810000000d04d93a8100000007231798810000000e6523ff010000000c12c35a01000000084157a001000000063101b80100000006f721ef01000000027a00b0010000000e6523ff010000000c12c35a01000000084157a001000000063101b80100000006f721ef01000000027a00b001000000092f17e20100000006f721ef0100000003b7010801000000027a00b001000000031880dc01000000000000000,0x6094c20000,6⟩,
  ⟨⟨[0,0,1,1,2,9,11],⟨[0,1],[]⟩⟩,[(10401,.height 4),(10401,.height 5),(10401,.height 6),(52376,.vote 2 3),(6020,.vote 5 6),(10401,.nested 2 3)],0x1000000139b8ce20100000010d8cf48e10000000dcbace3010000000b78867d0100000015a65595e1000000124cc748a10000000e6a44dcc10000000b78867d010000000e1611afc10000000c0d50168100000006d239b1010000000c57b4e34100000006d239b1010000000eace263e10000000b555b3141000000082306650100000005cfdfff010000000689dbfee100000002532666010000000b555b314100000005cfdfff010000000689dbfee100000002532666010000000689dbfee1000000025326660100000002e7efff81000000000000000,0xc120c20000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group47 : List Query := [
  ⟨⟨[0,0,1,1,2,9,13],⟨[0,1],[]⟩⟩,[(7883,.height 4),(7883,.height 5),(7883,.height 6),(61317,.vote 2 3),(7475,.vote 5 6),(7559,.nested 2 3)],0x10000000f0c9ff9010000000cf3d267210000000ac0c3080100000008f46c5a010000000f56f005410000000da2cd05010000000af1abc88100000008cf582a010000000adb04d541000000094e042481000000055bbefe01000000092c324e41000000054934e6010000000a0a78c581000000085655c54100000005df901c010000000467ac150100000004c143df8100000001c311a20100000005df901c010000000467ac150100000001c311a20100000002a49a730100000001c311a201000000000000000,0x501180c0900000,6⟩,
  ⟨⟨[0,0,1,1,2,9,15],⟨[0,1],[]⟩⟩,[(7748,.height 4),(7748,.height 5),(7748,.height 6),(62403,.vote 2 3),(7659,.vote 5 6),(6693,.nested 2 3)],0x10000000ef4cae6010000000ce28c67e10000000afafbd101000000092174ac010000000fc25156e10000000d29b40b010000000af7d8980100000008a8b878010000000ad04de9c10000000944d51181000000056e66620100000008cf7268c100000005320848010000000a3cec4c8100000007f45237c1000000060fb4540100000004545c3c010000000477bca18100000001bb58180100000004545c3c0100000001bb58180100000001bb581801000000000000000,0x1408c060480000,6⟩,
  ⟨⟨[0,0,1,1,2,9,18],⟨[0,1],[]⟩⟩,[(10634,.height 5),(7596,.height 6),(9555,.vote 1 2),(52422,.vote 2 3),(10679,.vote 5 6),(6077,.nested 2 3),(3038,.successor 3)],0x10000000e42ee0fc10000000cbbbfd981000000087d2d020100000007a3da3e010000000ca347cfc1000000095692ffe100000006ca96200100000005f1435c010000000d699b4bc10000000be26d158100000006ca877a01000000087d403be10000000517f0980100000007cdf8686100000005a8d7ee4100000003654b1001000000028bf84c01000000043ea267e100000001b2a58801000000069f052bc100000005f129b981000000028be9a601000000043ea267e100000001b2a5880100000001b2a93181000000000000000,0x3830000310362010060000000,6⟩,
  ⟨⟨[0,0,1,1,2,9,19],⟨[0,1],[]⟩⟩,[(10766,.height 5),(7690,.height 6),(9214,.vote 1 2),(52599,.vote 2 3),(10502,.vote 5 6),(6152,.nested 2 3),(3076,.successor 3)],0x10000000e703678010000000ce430a2010000000898206c0100000007bc1d2e010000000cb7962d01000000097423aa0100000006e019f001000000060416b2010000000d94333a010000000c082d640100000006e019f0010000000898206c01000000052813740100000007dcd0c30100000005bac0480100000003700cf801000000029409ba01000000044c10360100000001b8067c01000000060416b201000000029409ba01000000044c10360100000001b8067c0100000001b8067c01000000000000000,0x630003206c40200c000000,6⟩,
  ⟨⟨[0,0,1,1,2,9,23],⟨[0,1],[]⟩⟩,[(58,.height 5),(6490,.height 6),(15886,.vote 1 2),(36422,.vote 2 3),(30951,.vote 3 4),(10192,.vote 5 6)],0x1000000069114720100000005d5bd76010000000518bdac01000000045f0f7e010000000517e9450100000004527c7f8100000004527c7f8100000003a3b8820100000005d7664401000000051c0f480100000003a561500100000003a3b8820100000002ea0a5401000000045a15140100000002e6b8b80100000002e6b8b801000000022d0a8a01000000022d0a8a0100000001735c5c010000000004fa6a010000000003519c01000000000000000,0xc82a50000000,6⟩,
  ⟨⟨[0,0,1,1,2,9,27],⟨[0,1],[]⟩⟩,[(16206,.height 5),(16206,.height 6),(51383,.vote 2 3),(16206,.nested 2 3)],0x100000016e9440e8100000013bddd8d010000000e16395c010000000b9768400100000016ddaca641000000150e045c410000000e7d4250010000000c130c980100000014602540810000001134bebf01000000090e49720100000011a8a8d181000000090e4972010000000f651675010000000d6ecacf81000000073ea12801000000056ef8de010000000a3012a041000000039f5094010000000a3012a041000000039f509401000000048724b901000000000000000,0x20600,6⟩,
  ⟨⟨[0,0,1,1,2,9,31],⟨[0,1],[]⟩⟩,[(13388,.height 5),(13388,.height 6),(59837,.vote 2 3),(13388,.nested 2 3)],0x100000012ed608101000000104f1162010000000ba326c2a100000009936a800100000012e3cd16810000001164c472810000000bf845200100000009f98ef00100000010d52135010000000e36d21601000000077b2b34010000000e56bd7901000000077b2b34010000000cb7c972010000000aa91d908100000005fc229001000000047d19ec01000000083aaf860100000002fe11480100000002fe114801000000000000000,0x403000,6⟩,
  ⟨⟨[0,0,1,1,2,9,41],⟨[0,1],[]⟩⟩,[(9568,.height 4),(29432,.height 6),(34126,.vote 2 3),(244,.successor 1),(13163,.nested 2 3),(6825,.successor 3),(6641,.both 4 5)],0x100000019c81b594100000017841d747100000013d69bbba1000000102929d2710000001a94d24b6100000015ad84b4b100000011ffea84710000000e315ab6010000001193d77311000000102933255100000008ce42acd10000000e3168b25100000006f79175a100000017da5a3bf100000014e6966b310000000fc5bc7fd10000000cd1f585810000000cd2012d2100000006941cd0010000000c423aba810000000931aeaaa100000005842cf1d100000003ad7467a100000003ad7dba81000000000000000,0x100000,5⟩,
  ⟨⟨[0,0,1,1,2,9,43],⟨[0,1],[]⟩⟩,[(9878,.height 4),(29279,.height 6),(34424,.vote 2 3),(13283,.nested 2 3),(6872,.successor 3),(6264,.both 4 5)],0x100000019f954a20100000017af043e6100000013de941f010000001042e15a810000001aa7e12dc100000015d3e7746100000012037755010000000e424c3b0100000011b1ce08c10000001042f5120100000008d6cb6b810000000e4269ce4100000006fbbbba010000001b87c9741100000014f324cf4100000011d806d6c10000000cd1b199410000000cd1ca3ea1000000068b5b9a01000000094716d6e100000003b5ff470100000003b612fe81000000000000000,0x100000,5⟩,
  ⟨⟨[0,0,1,1,2,9,45],⟨[0,1],[]⟩⟩,[(351,.height 0),(7050,.height 4),(26143,.height 6),(56208,.vote 2 3),(351,.successor 1),(351,.successor 3),(9547,.both 4 5)],0x100000015dc908ed1000000130549d5c100000013f7be82e1000000102dfdf3d1000000147b41879100000010b18322910000001212da51a10000000dff395a010000000e491818f10000000c643c8ff1000000089a857df1000000091e0f00d100000006b5a7cae100000014212e24f10000001065249ad10000000f50563bf10000000c0a165d5100000008c3df270100000005d7ea1a0100000005aea669f100000003c9c163e1000000000000000,0x20000000,5⟩,
  ⟨⟨[0,0,1,1,2,9,47],⟨[0,1],[]⟩⟩,[(33280,.height 6),(50826,.vote 2 3),(15894,.wait 4 5 4)],0x10000001726398fc1000000143c1d722100000014df7ff741000000115201548100000015c2dd884100000012355ee58100000012ee1519410000000f525383c10000000f60a734010000000d6f3c5601000000098c669a010000000a6fc42b01000000079afbbc0100000018de879d0100000013775d7dc1000000137c0f02e10000000e27d53e210000000b2872000100000007704c000100000003e2c4fe81000000000000000,0x20000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated47 : group47.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group48 : List Query := [
  ⟨⟨[0,0,1,1,2,9,59],⟨[0,1],[]⟩⟩,[(44675,.height 6),(17033,.vote 2 3),(25528,.nested 2 3),(12764,.successor 3)],0x100000024da12120100000021ffae170100000017c6856a0100000013bbd0290100000022f3224f010000001eab90000100000014af4461010000001067b2120100000020cf5cd1010000001df4f8d6010000000fb11ae80100000019ad5cc3010000000c201fc30100000024329a5dc10000001d0173870100000013f8a5e4010000000efa7c6b010000001565c93b8100000009fc52f2010000000721e7a401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,2,9,63],⟨[0,1],[]⟩⟩,[(36523,.height 6),(63477,.vote 2 3)],0x100000020a77388010000001c92851701000000187d96a6010000001468a83501000000187d96a6010000001468a835010000001468a835010000001053b9c4010000001c92851701000000187d96a6010000001053b9c4010000001053b9c4010000000c3ecb53010000001468a835010000001053b9c4010000001053b9c4010000000c3ecb53010000000c3ecb53010000000829dce201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,2,11,2],⟨[0,1],[]⟩⟩,[(5804,.height 4),(16394,.height 6),(36801,.vote 2 3),(21765,.vote 5 6),(5764,.nested 2 3),(2882,.successor 3),(9189,.nested 5 6),(1400,.slope 4 5)],0x1000000111f9ac2410000000f4c65a8010000000bcae48c4100000009f024a8c10000000e20d706a10000000bafc3b941000000099004332100000007a91b26e10000000cb8d4c7810000000b45ce7ac10000000671077d41000000080d503a6100000004d4c6fd81000000073f24fe0100000004069cab810000000406aefb01000000019c45fe0100000009e05fcb4100000008db4db001000000051b52aec100000006daf1bf4100000003a26c2be10000000647bccf8100000005a2d981c1000000026a5882410000000406a13f61000000019c3b018100000004069cab81000000019c375801000000019c45fe01000000000000000,0x4002110008000,5⟩,
  ⟨⟨[0,0,1,1,2,11,3],⟨[0,1],[]⟩⟩,[(5086,.height 4),(16147,.height 6),(38142,.vote 2 3),(21257,.vote 5 6),(5538,.nested 2 3),(2769,.successor 3),(9224,.nested 5 6),(1837,.slope 4 5)],0x10000000fda7c2b010000000eb3708d410000000b32294e010000000975610c010000000d6a0494e10000000b17ae02010000000907a63a0100000007395d80010000000bb5ae01810000000ad5133a010000000630a2810100000007bcb8d1c100000004a4780c0100000006f6931c8100000003de57d50100000003de4ead41000000018c2322010000000882e4054100000004d0f7a6010000000673449c01000000035b05ab01000000056a98430100000002524aac0100000003de60fcc1000000018c31c80100000003de4ead41000000018c232201000000018c1bcf01000000000000000,0x801088082000,5⟩,
  ⟨⟨[0,0,1,1,2,11,5],⟨[0,1],[]⟩⟩,[(1597,.height 4),(5182,.height 5),(4591,.height 6),(7730,.vote 1 2),(53315,.vote 2 3),(25792,.vote 5 6),(1793,.slope 4 5)],0x10000000867d524010000000753075301000000064f8c5281000000050a3ff48100000005be05af010000000478b95101000000050a3ff48100000003c4f3968100000006608e9201000000057c3f4e0100000003b3a0c6010000000352aaff0100000002cf518201000000030494c301000000023ad87981000000018a0c77010000000106b2fa0100000002c94819010000000207553801000000020755380100000001456257010000000122e1550100000000c1eb8e0100000000c1fa3401000000000000000,0xe000040630418c0606082c02003000000000000,7⟩,
  ⟨⟨[0,0,1,1,2,11,7],⟨[0,1],[]⟩⟩,[(2904,.height 4),(2904,.height 5),(5808,.height 6),(6849,.vote 1 2),(53996,.vote 2 3),(27539,.vote 5 6)],0x100000009165ae00100000007f38f84010000000766515001000000060ee7400100000006d0c4280100000005846e0801000000062a99180100000004de42f8010000000723d9b001000000062a991801000000043817e80100000003e5026001000000033ed75001000000035a892801000000026f217c0100000001f2813001000000014c5620010000000229e4e001000000019f6ba80100000000f940980100000000a62b100100000000a62b1001000000000000000,0x1800041104410400982083000000000000,6⟩,
  ⟨⟨[0,0,1,1,2,11,9],⟨[0,1],[]⟩⟩,[(10538,.height 4),(10538,.height 5),(10538,.height 6),(46049,.vote 2 3),(11797,.vote 5 6),(10538,.nested 2 3)],0x10000001405687e0100000011395bc6c10000000e21ef68010000000bc6f22c01000000171cd4dcc1000000128c8a38810000000f4f6e06010000000bc6f22c010000000e6d4f0f810000000c5db17b010000000710f7b4010000000c83614ec10000000710f7b4010000000b7b92848100000005e3791601000000069fe838c1000000025afd3c010000000ede5e8ac10000000b7b928481000000083e76520100000005e3791601000000069fe838c1000000025afd3c01000000069fe838c1000000025afd3c0100000002f1bc8b01000000000000000,0x3008420000,5⟩,
  ⟨⟨[0,0,1,1,2,11,11],⟨[0,1],[]⟩⟩,[(7117,.height 4),(12619,.height 5),(9868,.height 6),(53433,.vote 2 3),(4346,.vote 5 6),(9868,.nested 2 3),(2751,.slope 4 5)],0x1000000125fb8d5010000000fc132c7810000000cdc17e1010000000aa1078ea100000014b1779c81000000105d56b4010000000d31a6f48100000009e2acc8810000000d22acba010000000b349acb01000000063e2389010000000b7b2fa401000000063e2389010000000ac0ad0f010000000583a0f40100000006341512810000000234a6c80100000009fbe8be8100000004bedca38100000006341512810000000234a6c80100000006341512810000000234a6c80100000002c1d07a01000000000000000,0x2012324860000,6⟩,
  ⟨⟨[0,0,1,1,2,11,13],⟨[0,1],[]⟩⟩,[(5570,.height 4),(8908,.height 5),(7239,.height 6),(69999,.vote 2 3),(6615,.vote 5 6),(1669,.slope 4 5)],0x10000000f5f145f010000000d594e52810000000c68d4110100000009efcd61010000000adc27f881000000086ed3e9810000000a0d0bf381000000079fb7e4810000000b5388460100000009b5503c010000000678e0280100000005a9c4230100000004daa81e010000000564bacc01000000040b8c1901000000026d540f01000000019e380a01000000053263d58100000003942bcb81000000019e380a01000000019e380a01000000000000000,0x301204060000,6⟩,
  ⟨⟨[0,0,1,1,2,11,15],⟨[0,1],[]⟩⟩,[(5673,.height 4),(8471,.height 5),(7072,.height 6),(69483,.vote 2 3),(7900,.vote 5 6),(1399,.slope 4 5)],0x10000000f044ca0010000000d0a7870010000000c2cc9760100000009c0281d010000000aac93cb81000000084d952b8100000009e23eeb810000000783404b810000000b10a44001000000097bfa80010000000652a70001000000058852200100000004bdfd40010000000544e0800100000003f3a86001000000025efea0010000000194a9c001000000038f97eb810000000194a9c0010000000194a9c001000000000000000,0xc048110c0000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated48 : group48.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group49 : List Query := [
  ⟨⟨[0,0,1,1,2,11,18],⟨[0,1],[]⟩⟩,[(10722,.height 5),(7659,.height 6),(1185,.vote 1 2),(45806,.vote 2 3),(25437,.vote 3 4),(6127,.nested 2 3),(3064,.successor 3)],0x10000000e613e12410000000cd6d7e281000000096a571e8100000007b41a66010000000bd47eccc1000000096a4b37a1000000076af9b20100000005b4c0a3010000000a7fdd4301000000096a56342100000005b4ccd80100000007b40641c100000004478ea58100000005b4d11dc1000000029160930100000004479c612100000001b640620100000006ad1c594100000005fdd65a81000000029159400100000004478a11a100000001b631bc0100000001b63cb881000000000000000,0x90810900c00,6⟩,
  ⟨⟨[0,0,1,1,2,11,19],⟨[0,1],[]⟩⟩,[(10522,.height 5),(7516,.height 6),(1661,.vote 1 2),(45784,.vote 2 3),(25498,.vote 3 4),(6013,.nested 2 3),(3006,.successor 3)],0x10000000e1c7a4fc10000000c996ac981000000093d4ecc81000000078f40ce010000000baa590141000000093d65afe10000000747a1d80100000005999030010000000ac0509721000000093d4110e100000005997f1901000000078f54f24100000004332c2401000000059995ae4100000002851a7c01000000043330b7e100000001ae11a80100000005e124298100000002850bd601000000043330b7e100000001ae11a80100000001ae155181000000000000000,0x48408480300,6⟩,
  ⟨⟨[0,0,1,1,2,11,23],⟨[0,1],[]⟩⟩,[(6975,.height 5),(6975,.height 6),(2418,.vote 1 2),(57253,.vote 2 3),(26379,.vote 3 4)],0x10000000bb15863010000000a223b890100000008931eaf01000000070401d50100000007cb904201000000063c73680100000006c17d06010000000532602c0100000008931eaf01000000070401d5010000000532602c010000000532602c0100000003e5c82101000000031e39b4010000000256ab47010000000256ab4701000000018f1cda010000000256ab4701000000018f1cda01000000000000000,0x400600,6⟩,
  ⟨⟨[0,0,1,1,2,11,27],⟨[0,1],[]⟩⟩,[(15836,.height 5),(15836,.height 6),(52492,.vote 2 3),(15836,.nested 2 3)],0x100000016635b0d01000000134a7afa010000000deff055810000000b53a880010000001983c83b010000001492f510810000000f569ed8010000000bcc7a300100000013e90e310100000010d02e1e0100000008d95ba401000000114172b30100000008d95ba4010000000d2047ef01000000054f36fc0100000009f4871881000000038a24a80100000009f4871881000000038a24a801000000046cadd201000000000000000,0x41800,6⟩,
  ⟨⟨[0,0,1,1,2,11,31],⟨[0,1],[]⟩⟩,[(12298,.height 5),(12298,.height 6),(65478,.vote 2 3),(9926,.nested 2 3)],0x100000011f4ca90810000000f7c1721010000000b95ea4ac1000000096eb4100100000012d1fefb810000000f262aab410000000be95ac4010000000929a848010000000fed0ece810000000d745b5f010000000766f84e010000000c65f2848100000006df3e360100000008f6d91441000000041f8bba0100000006e582370100000002bfb27c0100000002bfb27c01000000000000000,0x106000,6⟩,
  ⟨⟨[0,0,1,1,2,11,43],⟨[0,1],[]⟩⟩,[(6659,.height 4),(29423,.height 6),(37564,.vote 2 3),(12276,.nested 2 3),(6138,.successor 3),(7941,.wait 4 5 4)],0x10000001852f29d210000001626e196f1000000128e35b4610000000f4ad0dbc100000018d0dbb281000000146fe2c6f100000010cb2cdac10000000d87c8022100000010aa039c010000000f4ad2d301000000086ec8ed010000000d87caf50100000006b7ca1d0100000014278756210000000c820c1af10000000c820e9001000000069398fa0100000008931c39f1000000036e0a4ec1000000036e0c4601000000000000000,0x4000080,5⟩,
  ⟨⟨[0,0,1,1,2,11,47],⟨[0,1],[]⟩⟩,[(30143,.height 6),(55460,.vote 2 3),(14397,.wait 4 5 4)],0x100000014f7727bc10000001253b9077100000012e7b80e610000000faff509c100000013b5ab71e1000000107de86d41000000111865fcc10000000de0a2f8210000000ded60d1010000000c2ae1ab0100000008a5e35f010000000973d6c28100000006e364390100000011a1bd73210000000cd25706f10000000a1b31c70100000006bccbda010000000385135ec1000000000000000,0x20000000,5⟩,
  ⟨⟨[0,0,1,1,2,11,59],⟨[0,1],[]⟩⟩,[(41978,.height 6),(22040,.vote 2 3),(23988,.nested 2 3),(11994,.successor 3)],0x100000022a081f7010000001ff23bee0100000015fb819a01000000128ac7c801000000202b6d0b010000001cd193ab0100000012c3f8e5010000000f6a1f85010000001ed4465d010000001c260054010000000ebe8c2e0100000018209d61010000000b64b2ce010000001b414cf7010000000e13002a01000000141b31e2810000000962001c0100000006b3c16601000000000000000,0x4,4⟩,
  ⟨⟨[0,0,1,1,2,11,63],⟨[0,1],[]⟩⟩,[(35342,.height 6),(64658,.vote 2 3)],0x10000001f992450010000001ba5ffc60100000017b2db3c0100000013bfb6b20100000017b2db3c0100000013bfb6b20100000013bfb6b2010000000fcc9228010000001ba5ffc60100000017b2db3c010000000fcc9228010000000fcc9228010000000bd96d9e010000000fcc9228010000000bd96d9e010000000bd96d9e0100000007e6491401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,2,13,2],⟨[0,1],[]⟩⟩,[(3493,.height 4),(3493,.height 5),(5733,.height 6),(5878,.vote 1 2),(48679,.vote 2 3),(32725,.vote 5 6)],0x100000009ab8ead010000000871a1af8100000007de43db0100000006725f1e0100000008a3996f0100000006725f1e0100000006725f1e010000000527ca36010000000777caf201000000066fd5b401000000045feb3801000000045feb38010000000357f5fa01000000039bda59010000000293e51b0100000001480b7e0100000003e75af601000000035173b781000000029a3ca401000000029a3ca40100000001f3ad7b0100000002579cfa0100000001f3ad7b01000000012bce7d01000000012bce7d0100000000c7defe0100000000c7defe01000000000000000,0x1b90000006207f8083e020000000000000,6⟩,
  ⟨⟨[0,0,1,1,2,13,3],⟨[0,1],[]⟩⟩,[(3261,.height 4),(3261,.height 5),(6491,.height 6),(6156,.vote 1 2),(50544,.vote 2 3),(30286,.vote 5 6)],0x10000000a2c5c4f0100000008e6b46381000000082d70690100000006c83d8a0100000009155a870100000006c83d8a0100000006b9225a01000000057308e80100000007fd75b20100000006e673ea0100000004b8705a0100000004b8705a0100000003a16e920100000003d0863c0100000002b984740100000001736b02010000000319085b81000000026dfc8401000000026dfc840100000001d27d630100000001d27d63010000000117e4d5010000000117e4d50100000000ba988e0100000000ba988e01000000000000000,0x1f1000003083e041e020000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated49 : group49.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group50 : List Query := [
  ⟨⟨[0,0,1,1,2,13,5],⟨[0,1],[]⟩⟩,[(8262,.height 6),(7492,.vote 1 2),(50418,.vote 2 3),(28910,.vote 5 6),(61,.both 1 2),(33,.successor 3),(891,.both 4 5),(2978,.nested 5 6),(954,.slope 4 5)],0x1000000071ca37c810000000650b62ff100000004c4a6c751000000048797881100000006294e7d510000000455fb183100000003c0242431000000038314db9100000005ba759d010000000505af6a910000000397d8df7100000003663c6f9100000002c9ff08e1000000023fa6603100000002029704d1000000012e5a58010000000163735231000000012ccaab2100000000f61ddb1100000000bf752aa100000000a3f70371000000006d4a58e100000000a3fa6f11000000006d51abe1000000000000000,0x6410000e09c10d601c0d30040000000000000,8⟩,
  ⟨⟨[0,0,1,1,2,13,7],⟨[0,1],[]⟩⟩,[(602,.height 4),(602,.height 5),(6512,.height 6),(9532,.vote 1 2),(50069,.vote 2 3),(1264,.vote 4 5),(31418,.vote 5 6)],0x10000000739059c010000000664e087010000000587ce4a0100000004bc45cc01000000066d7d1e0100000004bc45cc0100000004ab0c9e0100000003df8420010000000639d19401000000056e49160100000003d7381a0100000003d7381a01000000030baf9c0100000002850bd60100000001b983580100000001749ea001000000007890420100000000675714010000000033ab8a010000000022725c010000000022725c01000000000000000,0x7eff73f56200000c101c0c181e0838076030780c100000010000000000,12⟩,
  ⟨⟨[0,0,1,1,2,13,9],⟨[0,1],[]⟩⟩,[(8015,.height 4),(14427,.height 6),(57946,.vote 2 3),(6788,.vote 5 6),(6412,.nested 2 3),(6412,.nested 5 6)],0x10000000e82d689010000000c8a5a96010000000abfbb5c0100000008f51c22010000000fd3292b010000000d6faa33010000000afdbaf10100000008f51c22010000000a6401ea0100000008f51c2201000000055fddae0100000008f51c2201000000055fddae0100000005f8bd6c01000000047a8e110100000001ca9f3a0100000009da6bbf01000000080fcc850100000005f8bd6c01000000047a8e1101000000047a8e110100000001ca9f3a0100000002afeed70100000001ca9f3a01000000000000000,0x10040c0200000,6⟩,
  ⟨⟨[0,0,1,1,2,13,11],⟨[0,1],[]⟩⟩,[(5839,.height 4),(7647,.height 5),(6743,.height 6),(1210,.vote 1 2),(71996,.vote 2 3),(5661,.vote 5 6),(904,.slope 4 5)],0x10000000e5174ef010000000c6f28ea810000000b8d61d80100000009608822010000000bc1a9a201000000096088220100000009356cfa0100000007488756010000000a8cdce601000000090b067c01000000060759a801000000060759a8010000000485833e0100000005466e730100000003c49809010000000181d66a0100000004db04e4010000000383ef4d010000000242c19f010000000181d66a010000000181d66a01000000000000000,0x301201808c0000,6⟩,
  ⟨⟨[0,0,1,1,2,13,13],⟨[0,1],[]⟩⟩,[(1367,.height 4),(11829,.height 6),(8658,.vote 1 2),(62565,.vote 2 3),(5118,.vote 5 6),(6859,.nested 5 6),(3603,.slope 4 5)],0x100000009677534410000000835037f41000000063ce22f6100000005613b6941000000085450314100000005613b694100000004f466ffa10000000418c0398100000006d188144100000005e62f0e41000000040f7d0241000000040f7d0241000000035533308100000003b3f3c80100000002c6f6d601000000011c62bc0100000001dffac1810000000151c96381000000011c6db88100000001aa941a01000000011c62bc01000000000000000,0x7000c4202000000,6⟩,
  ⟨⟨[0,0,1,1,2,13,15],⟨[0,1],[]⟩⟩,[(621,.height 4),(7945,.height 5),(4563,.height 6),(12136,.vote 1 2),(65042,.vote 2 3),(6032,.vote 5 6),(3662,.slope 4 5)],0x1000000093a9aa90100000007c2fafe0100000005d0d1b20100000004d3bba80100000007c2fafe0100000004d3bba8010000000459320701000000035c1bfd0100000006f39d0e0100000005f687040100000003fc5af00100000003fc5af00100000002ff44e6010000000375cd23010000000278b71901000000010518d20100000000d35f540100000000f513420100000000f5134201000000000000000,0x3804340c302060000000,6⟩,
  ⟨⟨[0,0,1,1,2,13,18],⟨[0,1],[]⟩⟩,[(5505,.height 5),(5505,.height 6),(16330,.vote 1 2),(47548,.vote 2 3),(25111,.vote 3 4)],0x1000000093a7d5d0100000007ff7db7010000000626fe3e0100000005897e6b0100000006c47e11010000000554fe7a0100000004ebfe98010000000419fed4010000000626fe3e01000000053abe81810000000419fed4010000000419fed40100000003137f1f010000000275ff4c0100000001d87f7901000000013affa60100000003b0fef20100000003137f1f0100000001d87f790100000001d87f7901000000013affa601000000000000000,0x10432020c00000000,6⟩,
  ⟨⟨[0,0,1,1,2,13,19],⟨[0,1],[]⟩⟩,[(5456,.height 5),(5456,.height 6),(16326,.vote 1 2),(47676,.vote 2 3),(25085,.vote 3 4)],0x1000000092576100100000007ed4430010000000618f96001000000057ce0700100000006b51250010000000548d8200100000004e0c780010000000410a64001000000066705d801000000052ed3f8010000000410a640010000000410a64001000000030c7cb001000000027063c00100000001d44ad001000000013831e001000000030c7cb00100000001d44ad00100000001d44ad001000000013831e001000000000000000,0x82190080000000,6⟩,
  ⟨⟨[0,0,1,1,2,13,23],⟨[0,1],[]⟩⟩,[(3606,.height 5),(4512,.height 6),(16780,.vote 1 2),(44695,.vote 2 3),(30408,.vote 3 4)],0x100000006f4d0ac01000000060c8eaa0100000004bd218601000000043c0aa60100000005d3a2660100000004031e620100000003ce439f01000000030ed5460100000004d6896e0100000003ee476c0100000002fd8d7201000000032ce707010000000244a5050100000002045b8001000000018344a00100000001022dc001000000013581660100000000ce564401000000000000000,0x8c1a214400000,7⟩,
  ⟨⟨[0,0,1,1,2,13,27],⟨[0,1],[]⟩⟩,[(9138,.height 5),(9138,.height 6),(12407,.vote 1 2),(65214,.vote 2 3),(4103,.vote 5 6)],0x10000000f519aaa010000000d46b93e010000000a36671c010000000930f666010000000c9c01a1010000000930f66601000000082b85b001000000072614fa010000000df6ce25810000000bebecb98100000007d629e18100000007b9b5f20100000005cb4875810000000415c2d8010000000310522201000000020ae16c010000000310522201000000020ae16c01000000000000000,0x88000,5⟩,
  ⟨⟨[0,0,1,1,2,13,31],⟨[0,1],[]⟩⟩,[(7270,.height 5),(7270,.height 6),(13681,.vote 1 2),(64879,.vote 2 3),(6899,.vote 5 6)],0x10000000c2ff20e010000000a8ff3ea01000000081ff6b401000000074ff7a2010000000a8ff3ea01000000074ff7a201000000067ff8900100000005aff97e010000000b5ff2fc0100000009bff4d801000000067ff89001000000067ff8900100000004dffa6c01000000033ffc4801000000026ffd3601000000019ffe2401000000019ffe2401000000000000000,0x1820000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated50 : group50.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group51 : List Query := [
  ⟨⟨[0,0,1,1,2,13,45],⟨[0,1],[]⟩⟩,[(12372,.height 6),(76814,.vote 2 3),(7200,.vote 4 5),(3519,.both 1 2),(94,.both 4 5)],0x1000000099e77d4c100000008bbd73a410000000a7e3f092100000007c7444a4100000008abd9531100000006cf339de100000008b7a017110000000699547aa100000008772efd910000000783fc8ac1000000057ffe1c6100000004c56f06c10000000420e9f4c10000000481e4b12100000002cf7ac98100000002c3ee780100000000e06ca6c10000000005c628c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,2,13,47],⟨[0,1],[]⟩⟩,[(11910,.height 6),(8583,.vote 1 2),(72956,.vote 2 3),(6459,.vote 4 5),(92,.both 4 5)],0x10000000a9c3a5b010000000948b30fa100000008dbecd9010000000768a94f110000000949b9af810000000768a94f110000000787beb9810000000631dfe4410000000941a2acc100000007ef850ec1000000054b49d2c1000000054b49d2c100000003f95dbb81000000040bfc0e4100000002b4cc4f0100000002a97ee4010000000005a6b581000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,2,13,63],⟨[0,1],[]⟩⟩,[(21735,.height 6),(78265,.vote 2 3)],0x1000000136ebf28010000001100e743010000000e930f5e010000000c253779010000000e930f5e010000000c253779010000000c2537790100000009b75f94010000001100e743010000000e930f5e0100000009b75f940100000009b75f9401000000074987af0100000009b75f9401000000074987af0100000004dbafca01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,2,15,2],⟨[0,1],[]⟩⟩,[(14802,.height 6),(48601,.vote 2 3),(22266,.vote 5 6),(5023,.wait 4 5 4),(8964,.nested 5 6),(344,.slope 4 5)],0x10000000c658473610000000ac3f2e6d1000000098120013100000008334791610000000981200131000000083347916100000007c79098b1000000066dabf1d100000009225f0c0100000007d45178010000000538365001000000053836500100000003ea28bc01000000034324d3d1000000014e0d94010000000686463241000000058bbc96d100000004491ed56100000004491ed561000000032a89ffd100000003ea28bc01000000034321f20100000001f5145e0100000001f5145e01000000014e0d9401000000014e0fe241000000000000000,0x4400000010000800000000,5⟩,
  ⟨⟨[0,0,1,1,2,15,3],⟨[0,1],[]⟩⟩,[(13499,.height 6),(50201,.vote 2 3),(23118,.vote 5 6),(4325,.both 4 5),(8209,.nested 5 6),(647,.slope 4 5)],0x10000000abb8bf2c100000009ca33b131000000089c279941000000076a434ab1000000089c279941000000076a434ab100000007072f185100000005d1e1263100000007da68b41100000007212a37d100000004c3d0bc5100000004c3d0bc51000000039e3c45a100000002f4bb86a1000000012eb23c01000000050f6ac13100000003de2c96b100000003de2c96b100000002dd23903100000002fdba65d100000001cf13265100000001cf1326510000000140d7cda1000000012eb09621000000000000000,0x880002030008080000000,6⟩,
  ⟨⟨[0,0,1,1,2,15,5],⟨[0,1],[]⟩⟩,[(8066,.height 6),(7250,.vote 1 2),(51010,.vote 2 3),(29590,.vote 5 6),(40,.successor 3),(1099,.both 4 5),(2501,.nested 5 6),(444,.slope 4 5)],0x100000007252a28410000000657d1b36100000005a24cdc9100000004ad1baec10000000632428aa10000000484c0df4100000004a3e88ee100000003b104290100000005d871cb31000000051ef6e23100000003a76d3031000000037f1260b100000002d9ca8f6100000001f84221c1000000013e6e8e010000000178e983410000000120837bd1000000011c38497100000000c88b2a91000000008b58cd31000000005ced7361000000005ce9c9e1000000000000000,0x1808000e087060c701c0e000200000000000000,8⟩,
  ⟨⟨[0,0,1,1,2,15,7],⟨[0,1],[]⟩⟩,[(7156,.height 6),(10223,.vote 1 2),(48863,.vote 2 3),(1136,.vote 4 5),(31860,.vote 5 6),(10,.successor 3),(285,.both 4 5),(465,.nested 5 6)],0x100000006de885e7100000006117c13e1000000053d1756c100000004763e86c10000000607586941000000046e72ad41000000046d3fd42100000003a553400100000006257f2ad1000000056133b3d100000003d777cdd100000003cfabf451000000030f4d5aa100000001a1e00041000000017edcb201000000003d57cd710000000034a99461000000001a5010d1000000001193f6a1000000001181a721000000000000000,0x1fffffffff7ffffffffdfffffffff7ffffffffbffffffffbfffffff9ffffffcfffffc7ffff9dec00003bffcff6b8101c2e0cd3848e43892109f7100000fff9fee900002000000,42⟩,
  ⟨⟨[0,0,1,1,2,15,9],⟨[0,1],[]⟩⟩,[(5725,.height 4),(16458,.height 6),(57959,.vote 2 3),(3125,.vote 5 6),(6000,.nested 2 3),(8367,.nested 5 6),(2367,.slope 4 5)],0x10000000e0eb2c8e10000000c1d4097e10000000a789147e1000000089e62d2d10000000fa9ecfc310000000cbdd859410000000a9e7f2281000000080053f2c100000009efeccfe10000000887b192e1000000050b91c8e100000008aeceb241000000050b97472100000004857f948100000001cef8820100000009c6aa01c1000000078b36424100000005ab4592e100000003dc403fa10000000463ac85c100000001cf037e8100000001cf072801000000000000000,0x60040c040000,6⟩,
  ⟨⟨[0,0,1,1,2,7,5],⟨[0],[1]⟩⟩,[(26218,.vote 2 3),(25270,.vote 3 4),(17080,.vote 4 5),(14529,.vote 5 6),(1814,.both 3 4),(3380,.both 4 5),(4063,.nested 5 6),(7644,.late 1 7)],0x1000000081b00cb21000000080f626b0100000007a3141f41000000065dfb136100000005d0363b41000000045e5f43a100000003c27f27c10000000466d6352100000003b502144100000003f949bcf100000003c4b541510000000316d2b9f1000000025f0e978100000002093b410100000002a20bcad1000000018b7299d1000000018b6aba3100000000cce80e0100000002c3e6d461000000029c9603410000000199aa0421000000014e49ea4100000001168e96f1000000006f6b2501000000014e549441000000006f73a041000000006f6d53c1000000000000000,0x12298c000842000082491a5000000400000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,2,7,7],⟨[0],[1]⟩⟩,[(25811,.vote 2 3),(25373,.vote 3 4),(18270,.vote 4 5),(14367,.vote 5 6),(1656,.both 3 4),(3085,.both 4 5),(3709,.nested 5 6),(7730,.late 1 7)],0x100000007e8c8a101000000083cb9c91100000007cfe6d441000000062781420100000005faaf032100000004a9169f610000000405478a71000000046639e30100000003e36eef6100000004210258d100000003e709ec11000000033d887a010000000295c87c510000000231e79ea1000000029d065191000000019ebd09a1000000019ec1a94100000000e6155e010000000262598b2100000001312ed56100000000fe530f010000000065bce2a1000000013122e3410000000065b510210000000065b8c301000000000000000,0x100020200004926940000040000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated51 : group51.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group52 : List Query := [
  ⟨⟨[0,0,1,1,2,7,9],⟨[0],[1]⟩⟩,[(37737,.vote 2 3),(23273,.vote 3 4),(13362,.vote 4 5),(3419,.vote 5 6),(609,.nested 2 3),(463,.successor 3),(3619,.both 4 5),(6743,.both 5 6),(10775,.late 1 7)],0x10000000a851b82010000000acdaa7f310000000a49024e2100000007f95a248100000007ae0881c100000007123becf100000005f9034db1000000066c84c2a10000000554b5d98100000004032d2bf100000003edab8b51000000030f57d2f10000000392ee5c1100000002af7e7501000000037e66bee1000000023899a6d10000000152a5ecb100000000e894316100000003d9306651000000030a19d901000000033e7e15d1000000029af94561000000014d7be0a100000000de56124100000000de4d20e1000000000000000,0x6200020980830640c04000080000,7⟩,
  ⟨⟨[0,0,1,1,2,7,11],⟨[0],[1]⟩⟩,[(34526,.vote 2 3),(24536,.vote 3 4),(16110,.vote 4 5),(6328,.vote 5 6),(505,.nested 2 3),(3000,.both 4 5),(5589,.both 5 6),(9406,.late 1 7)],0x10000000a064dde0100000009d9e5d7c1000000095aad184100000007e4dd4c81000000072c9e8bc100000006e0c0dc3100000005d3a5900100000005e78b8e8100000004fe8f63a1000000038a392f21000000036724152100000002ac40c2310000000371301961000000029c19516100000003032b20910000000214be4a61000000013678e51100000000f1ea8a210000000284f0ac910000000228cfc541000000011465c01100000000b8443d2100000000b8474b01000000000000000,0x31000020a0008018320400000000000000,6⟩,
  ⟨⟨[0,0,1,1,2,7,13],⟨[0],[1]⟩⟩,[(8776,.vote 1 2),(26535,.vote 2 3),(28217,.vote 3 4),(17100,.vote 4 5),(11273,.vote 5 6),(971,.both 4 5),(1810,.both 5 6),(5317,.late 1 7)],0x100000006c87e4cc100000005e0af70d10000000598408ec100000004e82f2f010000000463ed60e100000004195ccb61000000038348a45100000003b7f171010000000323e801e100000002d64b175100000002abaebe31000000023530c8c1000000024ef5767100000001dc45e1a100000001c5ed2851000000014792f7010000000130d07ba100000000d048d34100000000def28da100000000b30d8821000000003bb43b21000000003ba511e1000000000000000,0x40021008840041211800000020000a600001204120000020000000000000,7⟩,
  ⟨⟨[0,0,1,1,2,7,15],⟨[0],[1]⟩⟩,[(8564,.vote 1 2),(27866,.vote 2 3),(27238,.vote 3 4),(17941,.vote 4 5),(11589,.vote 5 6),(512,.both 4 5),(954,.both 5 6),(5335,.late 1 7)],0x100000006f8bc2d81000000060f2b8ee100000005c776c381000000051e30ca0100000004940a1981000000046cba908100000003d52b7b8100000003eceb6001000000035a730d4100000003530e41a1000000031b13164100000002942b926100000002a1bed181000000021cd8dec100000001c8a7e621000000013d987041000000017a07c62100000000feb1f041000000005e5d3c81000000001f74fe41000000001f734001000000000000000,0xe180000f128f805e2d0b402f00f08442001a0003c600007d27e35c6200000c4000000000000000,13⟩,
  ⟨⟨[0,0,1,1,2,7,18],⟨[0],[1]⟩⟩,[(21464,.vote 2 3),(38699,.vote 3 4),(8848,.both 3 4),(4099,.successor 4),(5701,.late 1 6),(17393,.late 1 7),(3796,.slope 5 6)],0x1000000120b8d9601000000128edc92c100000010e7d956010000000cbce448010000000bad236f01000000087e2fc201000000076e7c0e01000000076e3afa01000000065e8746010000000bcc5369810000000c07f9e301000000087e174401000000054f03b701000000043f1e0081000000076e3c6c01000000032f3d1801000000054eb92781000000021f7adc01000000091524e1c1000000087de17a01000000054ea6d801000000032f225101000000021f6c3601000000021f7faa01000000000000000,0x70088000000000000,6⟩,
  ⟨⟨[0,0,1,1,2,7,19],⟨[0],[1]⟩⟩,[(19277,.vote 2 3),(37458,.vote 3 4),(9727,.both 3 4),(4506,.successor 4),(6800,.late 1 6),(18590,.late 1 7),(3642,.slope 5 6)],0x100000013ab3ed1b100000013eb721471000000121a645fb10000000e1a78a0a10000000cd636d0e100000009a27c6b310000000877bc72610000000844bc20410000000719fc27710000000f3ddb86b10000000d6ccd5721000000097c3afa9100000006223e6c0100000004d13e7301000000082b39912100000003803d846100000005d5bc42f100000002557efc010000000955f989f100000005d5bc42f100000003803e7a0100000002557efc0100000002557e0661000000000000000,0x70240000000000,6⟩,
  ⟨⟨[0,0,1,1,2,7,23],⟨[0],[1]⟩⟩,[(26975,.vote 2 3),(33640,.vote 3 4),(8601,.both 3 4),(3984,.successor 4),(4886,.late 1 6),(17566,.late 1 7),(4348,.slope 5 6)],0x1000000112d721991000000121dedd8410000001082b4bbc10000000c048f06f10000000b59e0cb5100000008c001a2c100000007e3d2b5c100000006dbabf45100000005d37610a10000000d9fbf0ee10000000c047fe4b100000007e3d2b5c100000005d3822c0100000003c322800100000007392a87e100000003188366a10000000528e00bc100000002105fac010000000528e00bc100000002105fac0100000002105390a1000000000000000,0x6008000000000,5⟩,
  ⟨⟨[0,0,1,1,2,7,27],⟨[0],[1]⟩⟩,[(24891,.vote 2 3),(47291,.vote 3 4),(2927,.late 1 6),(17569,.late 1 7),(7321,.slope 5 6)],0x10000000ee391b8010000000da884c2010000000c992c88010000000bf17d490100000009a71819010000000881e581010000000637805101000000075cb2e90100000005124db9010000000ab670530100000009a718190100000005124db90100000003ed1b210100000002c7e8890100000005b9fcf801000000036f97c801000000036f97c801000000024a653001000000036f97c801000000024a653001000000000000000,0x400000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated52 : group52.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group53 : List Query := [
  ⟨⟨[0,0,1,1,2,7,31],⟨[0],[1]⟩⟩,[(26863,.vote 2 3),(47379,.vote 3 4),(3030,.late 1 6),(16162,.late 1 7),(6566,.slope 5 6)],0x10000000df111a4010000000cca0fff010000000bcbfb3c010000000b5856be01000000091d9f3a010000000933405601000000070e29ee01000000070e29ee0100000004e91386010000000a31551901000000093340560100000004e913860100000004e913860100000002c3fd1e01000000055cb804010000000337a19c010000000337a19c0100000002251668010000000225166801000000000000000,0x400000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,2,7,39],⟨[0],[1]⟩⟩,[(734,.vote 2 3),(27023,.vote 3 4),(18120,.vote 4 5),(639,.successor 2),(9332,.both 3 4),(17386,.both 4 5),(26765,.late 1 7)],0x100000013273be401000000133f5c056100000011cabdeb2100000011375aa441000000106d1b3dc10000000ca0eac9810000000ad40e9be10000000b392a2bc100000009b56dc0410000000b69122b810000000b13106da100000009b56fa401000000065999d721000000053afadf410000000fdff8db010000000a46e8b0710000000a46eb0d2100000005fb816e0100000006b7ac0e01000000023d38b8c1000000023d3a9c81000000000000000,0x400000040000000000000,6⟩,
  ⟨⟨[0,0,1,1,2,7,47],⟨[0],[1]⟩⟩,[(36948,.vote 3 4),(22482,.vote 4 5),(5792,.nested 0 1),(2175,.successor 2),(10143,.both 4 5),(3605,.successor 5),(18855,.late 1 7)],0x10000000ddefd0ac10000001185c433810000000f16c4caf10000000b705811c10000000ddf5cb7e10000000b31afe0610000000a38c39691000000090153e1c1000000090154092100000007f353d4a100000006bbda4141000000059931c671000000055ac2623100000004234b5a610000000b32882bf1000000074d926bf1000000051ceb020100000003689cac01000000026f0baa61000000000000000,0x10000000000,5⟩,
  ⟨⟨[0,0,1,1,2,7,55],⟨[0],[1]⟩⟩,[(18303,.vote 2 3),(26367,.vote 3 4),(662,.successor 1),(18002,.both 3 4),(36666,.late 1 7)],0x10000001cb0ad76010000001b936b34e100000019c0f0e4a10000001661d40b310000001438d57311000000107a0ad5210000000eb30ca1e10000000dbe3121f10000000b953f089100000020515715110000001c8ebc917100000015811b6de100000010641738010000000c4b116a01000000115a29f5c10000000890b247410000000fa4cc859100000008320b9c010000000451cb3541000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,2,7,63],⟨[0],[1]⟩⟩,[(6893,.height 0),(10135,.vote 2 3),(57315,.vote 3 4),(25658,.late 1 7)],0x10000001836dc43a10000001812a357410000001534889701000000141291a20100000011347cd40100000011347cd4010000000e566806010000000e566806010000000b78533801000000125679bb410000000f785efb010000000b785338010000000b78533801000000089a3e6a010000000e56680601000000089a3e6a01000000089a3e6a0100000005bc299c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,2,9],⟨[0],[1]⟩⟩,[(3951,.vote 1 2),(58231,.vote 2 3),(7207,.nested 2 3),(589,.successor 3),(3622,.late 1 5),(21013,.late 1 6),(5387,.slope 4 5)],0x10000000e1713dd810000000bbf866d010000000bbf8bf22100000006b988e40100000005b7c901010000000b12e2492100000008be046f2100000005628e28010000000460ce450100000007b892562100000007b894a38100000003b1a7670100000006b7e2d521000000035c6c8e0100000007275912c10000000508badb2100000003053fa90100000002037fc60100000002037c1c81000000000000000,0x1e30cd90303e3c2000000,9⟩,
  ⟨⟨[0,0,1,1,2,11],⟨[0],[1]⟩⟩,[(7493,.vote 1 2),(62088,.vote 2 3),(11064,.vote 4 5),(57,.nested 2 3),(66,.both 4 5),(19232,.late 1 6)],0x10000000fd85c3d610000000da878f7d10000000cdc35ef110000000b5a0ab4010000000919991b61000000096d463d6100000007454812e100000009610b22e1000000073b16d2210000000bafb9c0610000000ab36931210000000669e87fa100000004511e6a410000000448f70341000000000a29f27100000000040ddb41000000000413b381000000000000000,0x204902000000,5⟩,
  ⟨⟨[0,0,1,1,2,13],⟨[0],[1]⟩⟩,[(14862,.vote 1 2),(66191,.vote 2 3),(3518,.vote 4 5),(18,.both 4 5),(15411,.late 1 6)],0x10000000d3dabbe010000000a97e8b58100000009cbd8ac01000000065a4f4c410000000659f238c100000009cbc54ac10000000659f238c100000004a16f73e100000004a108afc1000000096588b281000000089a062fa100000005293ac9a100000005293ac9a10000000370dec74100000000019532a100000000011b0d41000000000000000,0x101360102600000,16⟩,
  ⟨⟨[0,0,1,1,2,15],⟨[0],[1]⟩⟩,[(8536,.vote 1 2),(69520,.vote 2 3),(6130,.vote 4 5),(17,.both 4 5),(15798,.late 1 6)],0x10000000d4e91e6910000000b3ec78ca10000000a9654495100000008f181450100000007287cce310000000a1690b50100000007287cce3100000007351fac71000000057135f81100000009a230129100000008d186a1d1000000054a87a3d1000000054a87a3d10000000387114ba100000000010b53a1000000000000000,0x404d23001800000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated53 : group53.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [0,0,1,1,2,7,5,15,0,0,0,0,0] [0,0,1,1,2,15,9,0,0,0,0,0,0] 10 .many := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated3) (Vetted.join (Vetted.all validated4) (Vetted.all validated5))) (Vetted.join (Vetted.all validated6) (Vetted.join (Vetted.all validated7) (Vetted.all validated8)))) (Vetted.join (Vetted.join (Vetted.all validated9) (Vetted.join (Vetted.all validated10) (Vetted.all validated11))) (Vetted.join (Vetted.all validated12) (Vetted.join (Vetted.all validated13) (Vetted.all validated14))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated15) (Vetted.join (Vetted.all validated16) (Vetted.all validated17))) (Vetted.join (Vetted.all validated18) (Vetted.join (Vetted.all validated19) (Vetted.all validated20)))) (Vetted.join (Vetted.join (Vetted.all validated21) (Vetted.join (Vetted.all validated22) (Vetted.all validated23))) (Vetted.join (Vetted.join (Vetted.all validated24) (Vetted.all validated25)) (Vetted.join (Vetted.all validated26) (Vetted.all validated27)))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated28) (Vetted.join (Vetted.all validated29) (Vetted.all validated30))) (Vetted.join (Vetted.all validated31) (Vetted.join (Vetted.all validated32) (Vetted.all validated33)))) (Vetted.join (Vetted.join (Vetted.all validated34) (Vetted.join (Vetted.all validated35) (Vetted.all validated36))) (Vetted.join (Vetted.join (Vetted.all validated37) (Vetted.all validated38)) (Vetted.join (Vetted.all validated39) (Vetted.all validated40))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated41) (Vetted.join (Vetted.all validated42) (Vetted.all validated43))) (Vetted.join (Vetted.all validated44) (Vetted.join (Vetted.all validated45) (Vetted.all validated46)))) (Vetted.join (Vetted.join (Vetted.all validated47) (Vetted.join (Vetted.all validated48) (Vetted.all validated49))) (Vetted.join (Vetted.join (Vetted.all validated50) (Vetted.all validated51)) (Vetted.join (Vetted.all validated52) (Vetted.all validated53)))))))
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
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H2_R1_H1_R1.H3 := by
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
