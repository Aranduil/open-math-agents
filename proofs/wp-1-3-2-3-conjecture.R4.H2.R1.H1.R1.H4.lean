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
def tree0 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,2,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,2,18],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,2,19],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,2,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,2,27],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,2,31],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,0,1,1,3,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,3],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,1,3,5,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,5,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,5,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,5,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,5,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,5,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,5,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,3,5,9],true⟩ [⟨[],[0]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.split [.reserve,.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [0,0,1,1,2,15,9,0,0,0,0,0,0] [0,0,1,1,3,5,9,45,0,0,0,0,0] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,0,1,1,2,15],⟨[],[0]⟩⟩,[(4247,.height 5),(19828,.height 6),(68134,.vote 3 4),(7790,.slope 5 6)],0x10000001024d55f010000000e5999e5010000000d74037b010000000b6f69b98100000009198f30010000000668c49f0100000009198f30010000000668c49f010000000668c49f0100000003b7fa0e01000000081275ac0100000006ba0cba0100000004093ad60100000004093ad60100000002b0d1e40100000002b0c33e01000000000000000,0x60020000000000,5⟩,
  ⟨⟨[0,0,1,1,2,18],⟨[],[0]⟩⟩,[(9478,.height 3),(46490,.height 6),(15537,.vote 3 5),(661,.successor 2),(9839,.gap 3 5),(17995,.both 4 5)],0x1000000231fc858d10000001cf17469c100000020f73593810000001ac8dd0281000000144eca5cd100000012262e53a1000000144ec118f10000001226250fc10000000bac195cf10000000983740fe1000000218c379be10000001c8a4e49d10000001262edbd510000001262e228810000000a642ddc010000000ed1073fe10000000acb5d3fd100000004515d21e1000000045153de01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,2,19],⟨[],[0]⟩⟩,[(56404,.height 6),(5327,.vote 3 5),(666,.successor 2),(19468,.gap 3 5),(18135,.both 4 5)],0x100000024770df8b10000001e3c676c61000000224a3b30210000001c0f8de22100000015887f7811000000135b9f2c210000001588809ab1000000135ba04ec10000000cd49fb0b10000000aa7b1e1610000002a52848f610000001ff71758110000001532c864b10000001532c9d0010000000c9b7678010000000ae0ea08b10000000459f6a5610000000459f7c801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,2,23],⟨[],[0]⟩⟩,[(50317,.height 6),(3566,.vote 3 4),(20504,.vote 4 5),(908,.successor 2),(24705,.both 4 5)],0x100000024ef98a5010000001f69fcfbd100000021f8d3ae110000001c73395b110000001a5ed3527100000017681107e1000000125d7e33c10000000fd8376f010000000e83ce38d10000000b8d0e9aa100000026173bafa10000001de8c997710000001577de758100000010debe25010000000b3f296e0100000005ed8889a1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,2,27],⟨[],[0]⟩⟩,[(2366,.height 3),(53664,.height 6),(29313,.nested 3 4),(14657,.successor 4)],0x10000002b0a2dafc1000000273c267d8100000026ae2a394100000022e023070100000015cc14fa01000000117011838100000022e00211810000001d10042a41000000116fff34010000000d13ff670100000020de1c73810000001d101541410000000d140e0d0100000015cc0394e100000008b7ff9a0100000008b8034381000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,2,31],⟨[],[0]⟩⟩,[(42836,.height 6),(57164,.vote 3 4)],0x1000000264c61e0010000002182d5a4010000002182d5a4010000001cb949680100000017efbd2c01000000132630f00100000017efbd2c01000000132630f001000000132630f0010000000e5ca4b4010000001cb949680100000017efbd2c010000000e5ca4b4010000000e5ca4b4010000000993187801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,3,0],⟨[],[0]⟩⟩,[(33476,.height 6),(16393,.vote 5 6),(667,.successor 2),(8661,.nested 3 4),(18153,.both 4 5),(22650,.nested 5 6)],0x10000001a540b8651000000162e96176100000015e88174c100000012261f26a10000000f536274310000000c196a11510000000f53628d810000000c196a266100000009adecb8d1000000074272dfa10000000ae3a6d131000000060cb074c1000000060cb089e1000000026b77fc01000000102831e2610000000d4f34c1f10000000d705d82c10000000ae3b732a10000000810fa8031000000060cbe1b510000000810fa9981000000060cbe306100000003a140c2d1000000026b82e7a1000000060cb508a1000000026b7b94a1000000026b7ba581000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,3,0],⟨[0],[]⟩⟩,[(12018,.height 5),(6123,.vote 1 2),(19843,.vote 2 3),(18363,.vote 3 4),(26613,.vote 4 5),(2952,.nested 2 3),(6187,.both 3 4),(7901,.nested 4 5)],0x10000000b6003ff210000000a50495fc100000008ef1251e1000000062868ab91000000057019eea10000000616243cb1000000047d45c43100000003969a503100000002c4464761000000043e38eb31000000022e61c2d1000000022e66708100000000eb939e0100000007e5280bd1000000073bebb821000000062c3118c10000000540c3d9e100000002efe4029100000002ad5f14a10000000359851b31000000023054b9310000000149a9453100000000ed1f0b61000000027966b7c100000000d320fde100000000d324bc01000000000000000,0x9092040000,5⟩,
  ⟨⟨[0,0,1,1,3,1],⟨[],[0]⟩⟩,[(21599,.height 6),(18327,.vote 3 4),(11600,.vote 4 5),(16129,.vote 5 6),(430,.successor 2),(5588,.nested 3 4),(11713,.both 4 5),(14614,.nested 5 6)],0x100000012f9b10241000000112c9038910000001138ea35010000000f9d05b5210000000aedcceff1000000095e3528e100000009e351e04100000007ce741ac1000000063eb8fd5100000004af13f2a100000007ce8dd71100000003e746eb8100000003e7365701000000018faf56010000000a25fb3591000000095e485d210000000576e742f100000004af2726e1000000053443de4100000003e73dc3c1000000025782a651000000018fb546a100000004af288941000000018fbc99a1000000018faf5601000000000000000,0x400,4⟩,
  ⟨⟨[0,0,1,1,3,2],⟨[],[0]⟩⟩,[(16891,.height 6),(19526,.vote 3 4),(19561,.vote 4 5),(26491,.vote 5 6),(3103,.nested 3 4),(6504,.both 4 5),(7924,.nested 5 6)],0x10000000ec0eb8c410000000d01893b010000000f2283bf410000000d3821738100000008f3485981000000089d2b6b010000000842f8ecc1000000072d9ecc6100000005c2f9188100000004e027030100000005c1b38aa10000000396d217410000000396ccb5210000000201188a01000000061d9552410000000533bf4b810000000299e1cd01000000022ae1736100000000ddf5ef010000000299dd7e8100000000ddf5ef0100000000ddf1a081000000000000000,0x124010000,5⟩,
  ⟨⟨[0,0,1,1,3,3],⟨[],[0]⟩⟩,[(14668,.height 6),(20524,.vote 3 4),(22533,.vote 4 5),(31197,.vote 5 6),(1961,.nested 3 4),(4110,.both 4 5),(5008,.nested 5 6)],0x10000000dc96e98410000000c3c7230610000000d4d3753c10000000becb1614100000008c7cc7021000000081f1eb64100000007ca541ba1000000068297f94100000005df69ab6100000004ddcf06c100000004c0e506410000000341410981000000034145df010000000228bfe8010000000349b1c14100000001a4defe41000000015eb6bed1000000008c4f36c100000001a4c41d01000000008c4090c1000000008c42fb81000000000000000,0x8400800000,5⟩,
  ⟨⟨[0,0,1,1,3,5,0],⟨[],[0]⟩⟩,[(25452,.height 7),(44465,.vote 5 6),(5734,.gap 4 6),(102,.both 5 6),(24246,.nested 6 7)],0x100000019f91308810000001652d5fee100000016a4692bb1000000131f04501100000013699c53c10000000fe4008f41000000118606cec10000000ea4af05210000000ea83ed1c10000000bc6b01f410000000c5a672c6100000008d7ed62c100000008e123ce610000000602b716c100000001e6c292e100000001e4ea0d410000000053d046e1000000005189ef8100000001d21e2c01000000004502040100000018a008f481000000151c4cece1000000156de019b1000000120afc401100000012331341c10000000ecff87f410000001071febec10000000db327f7210000000db6b7c3c10000000af7aa13410000000b68e01e610000000808e756c100000008349ec4610000000578b30ec10000000156e866e10000000154a20f810000000008f81ee1000000000643f5c100000001481a2401000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,0,1,1,3,5,0],⟨[0],[]⟩⟩,[(11701,.height 6),(14524,.vote 2 3),(19289,.vote 3 4),(14017,.vote 4 5),(21732,.vote 5 6),(370,.successor 1),(245,.successor 2),(3395,.both 3 4),(6670,.both 4 5),(8056,.nested 5 6)],0x10000000ca0cd55310000000cc26666a10000000b67e90ee1000000095e8df6510000000825acf26100000006ecd5613100000005b3f96b01000000061c4b00b100000004e36d3f2100000005b3e9d8410000000412d3b30100000003424803610000000271b840c1000000047b165c610000000412c710a100000002b73857c1000000020967d001000000020963539100000000d0918e010000000942378fc10000000825acc831000000084745d9a100000007551148e100000005b3fef75100000004e366ba6100000003aa8f293100000002d9fbfa0100000003424d8fb10000000271b89521000000034236e491000000020967d0010000000138dc206100000000d09524c100000002d9f4f6b10000000271a74c210000000138d8b3d100000000d08e4ba100000000d08ab4e1000000000000000,0x4888000000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,1],⟨[],[0]⟩⟩,[(31461,.height 7),(8138,.vote 5 6),(19197,.vote 6 7),(334,.successor 2),(334,.successor 3),(9410,.gap 4 6),(9077,.both 5 6),(22051,.nested 6 7)],0x10000001a964b01c100000017d691f99100000016bb8673e100000013fb56cb31000000151979f281000000112395bb2100000011d73280a10000000e3b09fa310000000f23dfb0b10000000be178fc710000000d5231fb010000000a843753c10000000869d182d1000000064f5410a10000000b9197ac1100000009770397310000000702e34dc100000005421f69a100000005421c7e01000000021a71cc010000000e5f91e3910000000b918f9b310000000d5234b7a10000000a8438973100000009772ab4a1000000075ca5ef710000000869d3b0a1000000064f5513610000000702dc970100000005421ad5c10000000327b504d1000000021a7078a10000000702e34dc100000005421f69a10000000327ba8311000000021a742221000000021a71cc01000000000000000,0x2000,3⟩,
  ⟨⟨[0,0,1,1,3,5,2],⟨[],[0]⟩⟩,[(14018,.height 7),(14969,.vote 3 4),(19934,.vote 4 5),(15292,.vote 5 6),(13431,.vote 6 7),(656,.successor 3),(3855,.both 4 5),(7182,.both 5 6),(10664,.both 6 7)],0x10000000eba666ac10000000d443777f10000000e6842bd210000000cf2dc966100000009ec59c591000000093fba49e100000007814fe4710000000679697881000000069480bf71000000058c9ca9a100000006797634a1000000049fdd6ca100000003b3136c6100000002c64b49c1000000054c8bc871000000049feee48100000002e1755211000000024ff28421000000024ff4c4b100000000ecc45d0100000009520abda1000000085306c561000000058ca8d5e1000000033cba330100000002c64f92a100000003b32724d1000000024ff2842100000001632883e100000000ecc28fc100000002c66126a100000000ecca732100000000eccc4061000000000000000,0x260000000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,3],⟨[],[0]⟩⟩,[(13226,.height 7),(18425,.vote 3 4),(21432,.vote 4 5),(15785,.vote 5 6),(10039,.vote 6 7),(619,.successor 3),(3637,.both 4 5),(6776,.both 5 6),(10061,.both 6 7)],0x10000000de5680e010000000c845d89110000000d6d9507710000000c379847a1000000095cda1af100000008b9f94f410000000714d2d501000000061bd2fa2100000006355db6b1000000053c6160c1000000061bd55401000000045d004221000000037d9c2fe1000000029e31a06100000004fff625d1000000045d0d38e100000002b7d637b1000000022e881cd1000000022e87741100000000df6a952100000007da835e01000000053c4efac1000000030dddf031000000029e21a161000000037d962e61000000022e75cd51000000014f11bb1100000000df5c7621000000029e39986100000000df68b52100000000df682e21000000000000000,0xa110000000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,5],⟨[],[0]⟩⟩,[(11524,.height 7),(25905,.vote 2 3),(17990,.vote 3 4),(17381,.vote 4 5),(3325,.vote 5 6),(5444,.vote 6 7),(682,.both 2 3),(3478,.both 4 5),(6480,.both 5 6),(7790,.nested 6 7)],0x10000000d4b7fa8710000000c447d87510000000ab538c831000000099cb7bf11000000087cb39ff100000007ca9ef4410000000562f8f5410000000479e671c100000006076e8ea100000004bafa3f710000000528b4b311000000042c43947100000002a7c7afc10000000280f893010000000497204131000000042c446c1100000002c8358a21000000021625923100000002162071b100000000d5a9440100000005b47f4ef10000000501e6004100000003569e3aa10000000280f413c100000002161c6a7100000000d5a60b0100000002ebce23210000000280f3df4100000001407f1f2100000000d5a7fdc100000000d5a3e3c1000000000000000,0x1500810004000,5⟩,
  ⟨⟨[0,0,1,1,3,5,7],⟨[],[0]⟩⟩,[(8018,.height 7),(1700,.vote 2 3),(28578,.vote 3 4),(23995,.vote 4 5),(17461,.vote 5 6),(8570,.vote 6 7),(2135,.both 4 5),(3977,.both 5 6),(5567,.both 6 7)],0x1000000095aa7b0810000000879bf70310000000862e3b791000000078ed5bd4100000006141014d100000005a15b59e1000000042412b51100000003889c9a1100000004182698710000000374538d2100000003afd78c7100000002e0fb65e1000000021e474c1100000001ca70d5c10000000340c5d35100000002b84522b100000001d2b8c8c100000001707511f1000000017081b6b100000000a3a916610000000312b700610000000189584a010000000147d4adf100000000831ea90100000001895b056100000000831af8010000000083251561000000000000000,0x120089014102498400020000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,9],⟨[],[0]⟩⟩,[(6076,.height 5),(6076,.height 6),(6076,.height 7),(46111,.vote 3 4),(19684,.vote 4 5),(15975,.vote 5 6)],0x100000011a7bac8010000000f9e38ec01000000104c0ee0010000000e428d04010000000b8b3534010000000a2f894c010000000947c15c010000000778317c010000000899eb680100000006ca5b8801000000061c8594010000000486e7b0010000000486e7b00100000003652dc401000000061c859401000000056eafa0010000000486e7b00100000003652dc401000000020981dc01000000015babe801000000061c85940100000004c0d9ac01000000056eafa001000000041303b801000000020981dc01000000015babe801000000020981dc01000000015babe801000000000000000,0xc480040000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [0,0,1,1,2,15,9,0,0,0,0,0,0] [0,0,1,1,3,5,9,45,0,0,0,0,0] 12 .minima := by
  have v := (Vetted.join (Vetted.all validated1) (Vetted.all validated2))
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .split [.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [0,0,1,1,2,15,9,0,0,0,0,0,0] [0,0,1,1,3,5,9,45,0,0,0,0,0] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [0,0,1,1,2,15,9,0,0,0,0,0,0] [0,0,1,1,3,5,9,45,0,0,0,0,0] 10 .one := by
  have v := Vetted.nil
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .split [.split [.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,2,15,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,15,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,15,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,15,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,15,18],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,15,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,15,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,15,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,15,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,15,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,15,63],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,2,18],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,2,31],false⟩ [⟨[0,1],[]⟩]],.split [.split [.leaf ⟨[0,0,1,1,3,2,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,2,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,2,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,2,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,2,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,2,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,2,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,2,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,2,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,2,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,2,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,2,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,2,34],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,2,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,2,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,2,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,2,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,2,51],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,2,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,2,59],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,2,63],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,3,3,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,13],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,3,3,15,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,15,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,15,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,15,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,15,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,15,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,15,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,15,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,15,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,15,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,15,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,15,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,15,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,15,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,15,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,15,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,15,51],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,15,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,15,59],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,15,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,15,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,15,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,15,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,15,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,3,3,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,27],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,3,3,31,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,31,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,31,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,31,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,31,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,31,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,31,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,31,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,31,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,31,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,31,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,31,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,31,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,31,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,31,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,31,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,31,51],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,31,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,31,59],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,31,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,31,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,31,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,3,3,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,51],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,59],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,3,63],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,3,5,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,3],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,3,5,5,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,37],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,69],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,77],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,101],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,103],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,109],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,5,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,3,5,7,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,7,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,7,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,7,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,7,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,7,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,7,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,7,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,7,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,7,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,7,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,7,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,7,37],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,7,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,7,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,7,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,7,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,7,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,7,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,7,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,7,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,7,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,7,103],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,7,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,7,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,7,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,3,5,9,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,9,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,9,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,9,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,9,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,9,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,9,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,9,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,9,19],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,9,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,9,27],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,9,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,9,37],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,9,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,3,5,9,45],false⟩ [⟨[0,1],[]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.split [.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,2,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,18],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,19],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,27],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,2,31],true⟩ [⟨[0],[1]⟩]],.split [.split [.leaf ⟨[0,0,1,1,3,1,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,1,2],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,1,3],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,1,5],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,1,7],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,1,9],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,1,11],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,1,13],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,1,15],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,1,19],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,1,23],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,1,27],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,1,31],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,1,33],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,1,35],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,1,37],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,1,39],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,1,41],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,1,43],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,1,45],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,1,47],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,1,51],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,1,55],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,1,59],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,1,63],true⟩ [⟨[0],[]⟩]],.split [.leaf ⟨[0,0,1,1,3,2,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,2,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,2,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,2,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,2,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,2,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,2,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,2,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,2,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,2,19],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,2,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,2,27],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,2,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,2,34],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,2,35],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,2,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,2,43],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,2,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,2,51],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,2,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,2,59],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,2,63],true⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,1,3,3,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,3,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,3,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,3,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,3,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,3,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,3,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,3,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,3,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,3,19],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,3,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,3,27],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,3,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,3,35],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,3,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,3,43],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,3,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,3,51],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,3,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,3,59],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,3,63],true⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,1,3,5,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,3,5,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,5,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,5,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,5,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,3,5,9],true⟩ [⟨[0],[1]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [0,0,1,1,2,15,9,0,0,0,0,0,0] [0,0,1,1,3,5,9,45,0,0,0,0,0] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,0,1,1,2,15,9],⟨[0,1],[]⟩⟩,[(5725,.height 4),(16458,.height 6),(57959,.vote 2 3),(3125,.vote 5 6),(6000,.nested 2 3),(8367,.nested 5 6),(2367,.slope 4 5)],0x10000000e0eb2c8e10000000c1d4097e10000000a789147e1000000089e62d2d10000000fa9ecfc310000000cbdd859410000000a9e7f2281000000080053f2c100000009efeccfe10000000887b192e1000000050b91c8e100000008aeceb241000000050b97472100000004857f948100000001cef8820100000009c6aa01c1000000078b36424100000005ab4592e100000003dc403fa10000000463ac85c100000001cf037e8100000001cf072801000000000000000,0x60040c040000,6⟩,
  ⟨⟨[0,0,1,1,2,15,11],⟨[0,1],[]⟩⟩,[(5900,.height 4),(13290,.height 6),(68271,.vote 2 3),(5149,.vote 5 6),(6363,.nested 5 6),(1027,.slope 4 5)],0x10000000da45b94410000000be26b40c10000000b6edb44c100000009332099010000000b934411c1000000099d524441000000096bdfe16100000007745b1fa100000009f2f6184100000008941d334100000005d66b694100000006317169c100000004a515848100000003deea5101000000018c5dba0100000004f8391641000000039570cea100000002528718c1000000018c5a1081000000018c5dba01000000000000000,0x180901810c0000,6⟩,
  ⟨⟨[0,0,1,1,2,15,13],⟨[0,1],[]⟩⟩,[(677,.height 4),(11901,.height 6),(9584,.vote 1 2),(62352,.vote 2 3),(4261,.vote 5 6),(7116,.nested 5 6),(4109,.slope 4 5)],0x100000008f7ffe101000000079af81281000000064c8ef10100000004cb400681000000079af8128100000004cb40068100000005310b9881000000039649c981000000067e486f01000000059f5a1f0100000003e17d7f0100000003e17d7f01000000033574f80100000002ac923e810000000111ccc60100000001fba19d0100000000e9c631010000000111db6c010000000111db6c01000000000000000,0x3804340e14180c000000,6⟩,
  ⟨⟨[0,0,1,1,2,15,15],⟨[0,1],[]⟩⟩,[(801,.height 4),(10018,.height 6),(11937,.vote 1 2),(62324,.vote 2 3),(6697,.vote 5 6),(5307,.nested 5 6),(2916,.slope 4 5)],0x10000000800e2c54100000006eb4f334100000005b5c67a4100000004803dc14100000006eb4f334100000004803dc14100000004803dc1410000000370aa708100000005f6a9ce41000000052b7934410000000395180041000000039518004100000002efdcce81000000025ad14a01000000010d90ca0100000000dcf89a8100000000d4bb3a8100000000d4b03e01000000000000000,0x1e0007443868180600000000,7⟩,
  ⟨⟨[0,0,1,1,2,15,18],⟨[0,1],[]⟩⟩,[(5361,.height 5),(5361,.height 6),(14757,.vote 1 2),(47527,.vote 2 3),(26995,.vote 3 4)],0x100000008fcb10d0100000007c9eec70100000006972c810100000005646a3b0100000006972c8101000000053149da01000000053149da0100000003fe87940100000005fdcb5e010000000517b9a98100000003fe87940100000003fe87940100000002fee5af0100000001cc2369010000000132c24601000000039846d20100000002fee5af0100000001cc23690100000001cc2369010000000132c24601000000000000000,0x800624c440c000000,6⟩,
  ⟨⟨[0,0,1,1,2,15,19],⟨[0,1],[]⟩⟩,[(5254,.height 5),(5254,.height 6),(15055,.vote 1 2),(47516,.vote 2 3),(26921,.vote 3 4)],0x100000008cec5ae0100000007a222ca0100000006757fe6010000000548dd020100000006757fe6010000000516c1dc010000000516c1dc0100000003ea1ef801000000062a572d0100000004fdb4490100000003ea1ef80100000003ea1ef80100000002ef973a0100000001c2f45601000000012ca2e40100000002ef973a0100000001c2f4560100000001c2f45601000000012ca2e401000000000000000,0x4003126220600000,6⟩,
  ⟨⟨[0,0,1,1,2,15,23],⟨[0,1],[]⟩⟩,[(2874,.height 5),(4683,.height 6),(16994,.vote 1 2),(44204,.vote 2 3),(31245,.vote 3 4)],0x100000006a330ad0100000005cafb8e0100000004f2c66f01000000041a915001000000057214470100000003c1aa090100000003ba26b20100000002e1f19301000000045781e601000000037f4cc70100000002a717a80100000002f4b9ec81000000021c84cd810000000191f1f301000000010bf6a20100000000f6ad6a0100000000a4739c01000000000000000,0x31836210400000,7⟩,
  ⟨⟨[0,0,1,1,2,15,27],⟨[0,1],[]⟩⟩,[(9098,.height 5),(9098,.height 6),(1929,.vote 1 2),(77499,.vote 2 3),(2375,.vote 5 6)],0x10000000f407022010000000d37d8a6010000000b2f412a010000000926a9ae010000000b6a4707010000000926a9ae010000000913d8c901000000070b414d010000000d9dc52d810000000b952db1810000000783feb981000000074f345201000000057b673d81000000030ce33a010000000208977c01000000030ce33a010000000208977c01000000000000000,0x218000,5⟩,
  ⟨⟨[0,0,1,1,2,15,31],⟨[0,1],[]⟩⟩,[(6425,.height 5),(6425,.height 6),(14611,.vote 1 2),(66989,.vote 2 3),(5549,.vote 5 6)],0x10000000ac54f95010000000955ab5f0100000007e6072901000000067662f3010000000955ab5f01000000067662f301000000067662f3010000000506bebd010000000a0d7d7a01000000089dd9440100000005be90d80100000005be90d801000000044eeca2010000000227765101000000016fa43601000000016fa43601000000000000000,0x62300000,5⟩,
  ⟨⟨[0,0,1,1,2,15,47],⟨[0,1],[]⟩⟩,[(13818,.height 6),(71412,.vote 2 3),(14702,.vote 4 5),(68,.both 4 5)],0x10000000c537aad010000000ac90b57610000000ac9cd7481000000093e9c01c10000000ac9cd7481000000093e9c01c10000000940b2a90100000007b5a5d1810000000ac3d2b541000000093a6eb3410000000627a6af410000000627a6af41000000049e674881000000031f06b9010000000316ac1c0100000000042d4e81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,2,15,63],⟨[0,1],[]⟩⟩,[(21120,.height 6),(78880,.vote 2 3)],0x100000012e1fc00010000001085bc80010000000e297d00010000000bcd3d80010000000e297d00010000000bcd3d80010000000bcd3d80010000000970fe00010000001085bc80010000000e297d00010000000970fe00010000000970fe00010000000714be80010000000714be800100000004b87f0001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,2,18],⟨[0,1],[]⟩⟩,[(21068,.height 5),(20427,.vote 2 3),(19804,.vote 3 4),(5201,.successor 1),(7851,.nested 2 3),(16456,.both 3 4),(9193,.successor 4)],0x10000001111e530410000000e7d13e08100000009011cfe8100000007e867c601000000090111c601000000079e706841000000049e048d81000000038547c6010000000dc1be97810000000b8b472f21000000060f5ae641000000060f4cdfa100000002a77e32010000000810c7b9c10000000694bac081000000023197530100000002318c1a81000000000000000,0x29890,5⟩,
  ⟨⟨[0,0,1,1,2,19],⟨[0,1],[]⟩⟩,[(20867,.height 5),(20856,.vote 2 3),(20517,.vote 3 4),(5004,.successor 1),(7732,.nested 2 3),(16206,.both 3 4),(8817,.successor 4)],0x100000010d9ce0ec10000000e4f020dc100000008e863f42100000007d3e27a4100000008e861e361000000078e7140e100000004964f97610000000381cc0cc10000000e46d0cb010000000b77c98f610000000611301b7100000006112d868100000002b181ac01000000067b1f938100000002290b36c10000000229092601000000000000000,0x53120,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,0,1,1,2,23],⟨[0,1],[]⟩⟩,[(17570,.height 5),(37156,.vote 2 3),(24792,.vote 3 4),(3665,.successor 1),(10241,.both 3 4),(6576,.successor 4)],0x10000000fcda977210000000d83b2242100000009d446117100000008999f56e10000000624a7bdc100000004ea12498100000004ea206bd100000003af8c89a10000000c1e49f14100000009d44932110000000624af0f0100000003af9f6201000000027514ec01000000027510b9a1000000000000000,0x1120,5⟩,
  ⟨⟨[0,0,1,1,2,27],⟨[0,1],[]⟩⟩,[(22208,.height 5),(24139,.vote 2 3),(42596,.vote 3 4),(10235,.nested 2 3),(821,.successor 3)],0x100000011da9016410000000fbfe1dd810000000bf0b3de810000000a07bd4f01000000105b9359210000000d0dae94c1000000098f8c4401000000072ba933010000000d12c9f4410000000af81bbb81000000053ff72d01000000098ccc39a100000004c7c6220100000002dc107281000000000000000,0x40,5⟩,
  ⟨⟨[0,0,1,1,2,31],⟨[0,1],[]⟩⟩,[(18320,.height 5),(34080,.vote 2 3),(47600,.vote 3 4)],0x100000010611d80010000000e54f9d0010000000c48d620010000000a3cb270010000000a3cb2700100000008308ec00100000008308ec00100000006246b10010000000c48d620010000000a3cb2700100000006246b100100000006246b10010000000418476001000000000000000,0x8000,4⟩,
  ⟨⟨[0,0,1,1,3,2,2],⟨[0,1],[]⟩⟩,[(12702,.height 6),(40229,.vote 0 1),(4182,.vote 2 3),(8534,.vote 4 5),(8633,.vote 5 6),(2959,.nested 2 3),(6202,.both 3 4),(7555,.nested 4 5),(9003,.nested 5 6)],0x10000000b9e4fa2a100000009ebb857a100000007582970210000000706f333810000000758274e810000000706f16cd1000000052c55a42100000004f5d78bc1000000069d353e7100000004224378f1000000042241b241000000027af60c810000000755c39a510000000633453ba100000003b854608100000003b8523ee100000002110bbc71000000042240abc10000000211229fd1000000021120d92100000000d3a8920100000007e5d911a1000000069d160fa100000004222534810000000422236dd1000000027addd5c100000004223c17e100000002111e0bf100000002111c454100000000d3a4e88100000005011788f1000000042226fb31000000021108ef41000000021107289100000000d39404c1000000027af1910100000000d3a6544100000000d3a4e881000000000000000,0x184c6300618888,7⟩,
  ⟨⟨[0,0,1,1,3,2,3],⟨[0,1],[]⟩⟩,[(9760,.height 6),(15006,.vote 2 3),(16110,.vote 3 4),(24521,.vote 4 5),(19995,.vote 5 6),(1589,.nested 2 3),(3331,.both 3 4),(4058,.nested 4 5),(5630,.both 5 6)],0x10000000a9f66068100000009848321a100000006beb25dd100000006b9e28be100000006546aea0100000005c635303100000004dd23a0f10000000460e96ba1000000051fbd55c100000003a624336100000003a6199bb10000000279a03a41000000055f294411000000047d16d79100000002ef40fe3100000002daf7913100000001d31250c100000002ef48b60100000001d31b788100000001d310e0d10000000103ffa4c1000000047084e9e100000002a9e3f8e10000000238366f910000000154ea7d610000000238525501000000011c251781000000011c1a7fd10000000071a0f0c100000002aa0126e100000001550126a1000000011c2415b10000000071a89be100000001550753410000000071afeee10000000071a77581000000000000000,0x1c501c712000300731c204010000000,8⟩,
  ⟨⟨[0,0,1,1,3,2,5],⟨[0,1],[]⟩⟩,[(6821,.height 6),(18946,.vote 2 3),(18533,.vote 3 4),(26793,.vote 4 5),(23746,.vote 5 6),(1014,.both 3 4),(1622,.nested 4 5),(2525,.both 5 6)],0x100000007f7df6b1100000007281366c100000005e9be17e100000005776c6f2100000004af9bf1a1000000041c83539100000004548ecd0100000003bc26e661000000038425fad100000002fa065ca100000002aa259bb1000000023f2a9d61000000039c4ea35100000002eba7ac91000000022a0cb0f10000000211aea071000000017cf41aa10000000211c0eff1000000017d02c0a1000000017609d09100000001007041210000000167c4f2d10000000175ab6aa100000000d305e91100000000bad62301000000009bb83191000000003e4a1b2100000000bacd1941000000003e41ecc1000000003e493fc1000000000000000,0x110c001c6a418624080018000038e1c0000400200000000000000,9⟩,
  ⟨⟨[0,0,1,1,3,2,7],⟨[0,1],[]⟩⟩,[(7317,.height 6),(18984,.vote 2 3),(18930,.vote 3 4),(28238,.vote 4 5),(21389,.vote 5 6),(1010,.both 3 4),(1616,.nested 4 5),(2516,.both 5 6)],0x100000008945e2e4100000007b66ce041000000065533aee100000005e98c8f4100000005227775a10000000480febf8100000004ae45a3a10000000412175dc100000003cb4d00210000000332cb914100000002f228c7c10000000278ac858100000003d482528100000003159b40c1000000024d45d6d1000000023c770861000000019960b901000000023c770861000000019960b90100000001a15d2941000000011d4c068100000001745c754100000000ba334a41000000009b268631000000003e14788100000000ba1f0bc1000000003e0a5941000000003e0a5941000000000000000,0x803250186080000c01070c3800100080000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,2,9],⟨[0,1],[]⟩⟩,[(8176,.height 6),(20324,.vote 2 3),(21687,.vote 3 4),(27423,.vote 4 5),(14684,.vote 5 6),(1881,.nested 2 3),(1881,.nested 4 5),(3943,.both 5 6)],0x1000000093c35f851000000084a0085a100000006e0bdaba1000000062fc4c541000000072ca149f1000000062a919801000000057889c1a1000000049c13286100000003223e79c1000000021522a71100000003d761e081000000028c2a9021000000049aea337100000003ebfded7100000002585486710000000317d0939100000001ebabce9100000002151a71310000000107fb2db100000001ebabce910000000102cc1b61000000032170dc7100000002a0c7383100000001eebf61d10000000193aed6410000000150639c11000000008692596100000001505958c100000000868a238100000000868a2381000000000000000,0x44b0083001d300eec730706407468400240c000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,0,1,1,3,2,11],⟨[0,1],[]⟩⟩,[(8316,.height 6),(20354,.vote 2 3),(21261,.vote 3 4),(28053,.vote 4 5),(14995,.vote 5 6),(1714,.nested 2 3),(1714,.nested 4 5),(3593,.both 5 6)],0x1000000097ad046b1000000088555da6100000007144356010000000669574bc1000000073e1f80c1000000064bd45d41000000059a7e5a0100000004c7f10421000000036fa6ca510000000261a9a7f100000003fbeff09100000002b55adfe100000004c6e00bd1000000040eb60cd1000000026d5858d1000000031bd458f100000001fdf29c010000000261a11451000000013adba75100000001fdf29c01000000011d5d02a100000002650ed411000000016fd9fc410000000132876a01000000007aa0daa100000001327cb181000000007a984701000000007a984701000000000000000,0x223010c01a603a330c32074c8400030000000,8⟩,
  ⟨⟨[0,0,1,1,3,2,13],⟨[0,1],[]⟩⟩,[(5019,.height 6),(9371,.vote 1 2),(28434,.vote 2 3),(20091,.vote 3 4),(22074,.vote 4 5),(12786,.vote 5 6),(719,.nested 4 5),(1506,.both 5 6)],0x100000005ffba98210000000567d3164100000004b1d94a81000000043804128100000003e42a69c1000000035ce169a10000000392a8c8810000000308350ec1000000029e6bd231000000022d1265e1000000022d1265e100000001d21097c1000000032bebbda100000002adb31e6100000001b141dfe100000001b141dfe1000000013633fa4100000001f9b4a0a10000000130b0aaa10000000130b0aaa100000000cf59694100000000bcefd821000000009a28d30100000000335dc54100000000336d4881000000000000000,0x5600000d33074c84c3a660e0d800e9983002030000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,2,15],⟨[0,1],[]⟩⟩,[(6500,.height 6),(23973,.vote 2 3),(21012,.vote 3 4),(28588,.vote 4 5),(17699,.vote 5 6),(720,.nested 4 5),(1509,.both 5 6)],0x100000007d1bbe3f1000000070f71c4e10000000628b08281000000058add86c10000000536db7b41000000048536c25100000004b4c1aa8100000004064948a1000000039c4d44310000000300a284310000000300a28431000000027b5c5c610000000429edc511000000038162cc1100000002304cda1100000002304cda11000000018aee382100000002cd24381100000001af8dde1100000001af8dde110000000123ef0821000000009a7c304100000000337e4c2100000000337f9801000000000000000,0x10540430001a9009d33870d04ea61804000600000000,8⟩,
  ⟨⟨[0,0,1,1,3,2,19],⟨[0,1],[]⟩⟩,[(1657,.height 5),(8145,.height 6),(17873,.vote 2 3),(25297,.vote 3 4),(27750,.vote 4 5),(15173,.vote 5 6),(1326,.nested 2 3),(2779,.both 3 4)],0x10000000afb57c00100000009f813c661000000085441afd1000000079cdbc1a100000007d7367fc1000000070aa441110000000663917df100000005a07b85e10000000698bfab51000000051f6c29a1000000051f76dd010000000402ef8201000000069596640100000005c1baa56100000003c55316a10000000314dec7610000000227c350e100000003aa33ae71000000028fb7f5c1000000028fbf180100000001d20f860100000001da24da7100000000ed0dd95100000000ed124ec1000000005ed07601000000011c8038c1000000005ed437e1000000005ed7c901000000000000000,0x4d4a4700009a418008000,7⟩,
  ⟨⟨[0,0,1,1,3,2,23],⟨[0,1],[]⟩⟩,[(14,.height 5),(7039,.height 6),(21876,.vote 2 3),(31740,.vote 3 4),(23423,.vote 4 5),(15895,.vote 5 6),(13,.both 3 4)],0x100000008aa57578100000007e09b9fa1000000071641b4b1000000064cec3361000000064c03749100000005829ff4210000000582a0479100000004b93cc72100000003f28872f10000000328bf0f6100000003efbcf501000000032659c801000000064a92f68100000005813dc8a100000003ee5b70610000000324b02961000000025b791821000000025e2897d100000001945f3441000000025c2987010000000192c65a010000000001ffe1610000000000cd14010000000000cc6d21000000000000000,0x80600008d4d20e0000000,8⟩,
  ⟨⟨[0,0,1,1,3,2,27],⟨[0,1],[]⟩⟩,[(14,.height 5),(5006,.height 6),(8709,.vote 1 2),(24747,.vote 2 3),(17933,.vote 3 4),(27507,.vote 4 5),(16072,.vote 5 6),(11,.nested 2 3)],0x1000000062a814a41000000059af5da81000000050b05b581000000047b8e6a0100000003f01a57410000000360160e0100000003ec8ff801000000035cf06401000000035bbf852100000002cba8020100000002400d7b81000000023db13c0100000004793b524100000003ea166c8100000002cb7c100100000001afa2a84100000001adab1e0100000002cba4588100000001ad09fc01000000012004e901000000011e7214010000000001fc1e210000000000cd14010000000000c96a81000000000000000,0x6000008c016980040000c0000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,2,31],⟨[0,1],[]⟩⟩,[(2,.height 5),(4664,.height 6),(11402,.vote 1 2),(29762,.vote 2 3),(24936,.vote 3 4),(18343,.vote 4 5),(10891,.vote 5 6)],0x100000005bc558e010000000536d6c00100000004b157f201000000042bd92401000000042bca7e0100000003a64bb00100000003a65a56010000000320db88010000000320c58f01000000029b4e1401000000029b4e14010000000215ddec01000000042b81400100000003a6111801000000029b30c8010000000215c0a0010000000190507801000000029b30c80100000001905078010000000190507801000000010ae0500100000000001d4c01000000000000000,0x301182344180082003000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,0,1,1,3,2,34],⟨[0,1],[]⟩⟩,[(7771,.height 2),(33333,.height 6),(5419,.successor 1),(7737,.gap 2 5),(15508,.gap 3 5),(12406,.nested 4 5),(17826,.successor 5)],0x1000000203d81f30100000019e9cf9d8100000011e1722c01000000118ce67ec100000011e1722c01000000118ce67ec10000000af2c0e2010000000a57c1ed8100000013108881010000000b8de0cc010000000b8de0cc01000000053308a1010000001ed974c78100000018437954410000000f990ee6810000000f990ee68100000008aa5474c10000000f9919e30100000008aa5d9c8100000008aa5d9c81000000037751520100000014cc312a010000000f9924df8100000008aa66c44100000008aa66c441000000037758a50100000008aa6fec0100000003775ff80100000003775ff801000000000000000,0x80,4⟩,
  ⟨⟨[0,0,1,1,3,2,35],⟨[0,1],[]⟩⟩,[(7458,.height 2),(33333,.height 6),(5537,.successor 1),(7985,.gap 2 5),(15443,.gap 3 5),(12354,.nested 4 5),(17891,.successor 5)],0x1000000200a9c2a0100000019c1c1b58100000011ca320601000000116fdc69c100000011ca320601000000116fdc69c10000000ae2f108010000000a448a7e8100000012fbef11010000000b8169e1010000000b8169e101000000052d65c2010000001f10b4f1c10000001829704a410000000f88523b810000000f88523b8100000008a10815c10000000f885d380100000008a1113d8100000008a1113d810000000373992c010000000f8868348100000008a11a654100000008a11a65410000000373a07f0100000008a1238d010000000373a7d2010000000373a7d201000000000000000,0x80,4⟩,
  ⟨⟨[0,0,1,1,3,2,39],⟨[0,1],[]⟩⟩,[(31895,.height 6),(6817,.vote 4 5),(3405,.successor 1),(17024,.both 3 4),(27239,.nested 4 5),(13619,.successor 5)],0x10000001cbecab5e1000000178ed025a100000016162406410000001583f263210000000ff586e0c10000000f9414b1010000000deaa91e410000000d8936ee810000001056dfa2810000000d9dbd8d01000000082b7360810000000620959e010000001c090f45e10000001677a26ba10000001261dceec10000000d9ddf1ec10000000a36675da10000000d9dcea4010000000a3659a2010000000620a444010000000415c2d8010000000a3659e3a10000000415c30c810000000415b81001000000000000000,0x20,4⟩,
  ⟨⟨[0,0,1,1,3,2,43],⟨[0,1],[]⟩⟩,[(3135,.height 2),(40759,.height 6),(660,.successor 1),(19142,.gap 2 5),(17822,.nested 4 5),(18482,.successor 5)],0x100000025163630410000001db107a5c100000013d7eea58100000013c51053010000001a7b8bf7010000001b33ae06c10000001086257b01000000107347288100000013eaccf80100000009f5667c01000000109900240100000007780cdd0100000022daf383410000001b62e2fcc100000010990b208100000016683193810000000c72c942c1000000109900240100000007780cdd010000000c72c01b0100000004fab33e010000000c72c942c100000004faba910100000004fab33e01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,3,2,47],⟨[0,1],[]⟩⟩,[(37111,.height 6),(21557,.vote 4 5),(8889,.gap 2 5),(18666,.nested 4 5),(13778,.successor 5)],0x10000002177362d410000001b41c18ac100000015f456270100000014dc999a8100000019fc6e760100000018a62de2410000001358c27e81000000124105f2010000001004d8e5010000000a6e524b810000000cea1cbf0100000007d2bea3010000001e93ed47a1000000185e7ff82100000011625fa78100000013b3c746810000000d09c6d3410000000cea0a6f8100000007d2affd0100000009cf51f30100000005371ffe01000000053718ab01000000000000000,0x440,4⟩,
  ⟨⟨[0,0,1,1,3,2,51],⟨[0,1],[]⟩⟩,[(3416,.height 2),(33333,.height 6),(9883,.successor 1),(12128,.gap 2 5),(15544,.gap 3 5),(7906,.nested 4 5),(17789,.successor 5)],0x10000001a9c0baac10000001565e85c41000000102fd00a410000000e730d65c1000000102fd00a410000000e730d65c1000000093cf16a4100000007803618c1000000131be438010000000b94c860010000000b94c86001000000053626f8010000001cf2ff938100000016a21b04010000000e2882c1810000000e2882c181000000076ba227010000000fa274e80100000008af96480100000008af96480100000003796f500100000008af96480100000003796f500100000003796f5001000000000000000,0x8,4⟩,
  ⟨⟨[0,0,1,1,3,2,55],⟨[0,1],[]⟩⟩,[(27583,.height 6),(1796,.vote 2 3),(17951,.vote 4 5),(7636,.successor 1),(16986,.both 3 4),(18699,.nested 4 5),(9349,.successor 5)],0x1000000177a777a4100000013f5fe6c4100000014609f4ba100000011522d63c10000000e4396d8810000000c39f240f10000000c39efd3610000000a304af6c100000010e77b44c10000000d95d54a610000000826a4e881000000061cfac40100000017dcc98cc1000000137dd16fc10000000f93ac34410000000a48e699f100000007d1fc1ec10000000dc948ad610000000a306da5d1000000061d096a0100000004135b9c010000000413628241000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,2,59],⟨[0,1],[]⟩⟩,[(38611,.height 6),(2345,.vote 2 3),(5325,.vote 4 5),(8394,.successor 1),(23502,.gap 2 5),(6715,.nested 4 5),(15109,.successor 5)],0x10000001e34bbc5e100000018f3eab3a1000000113d1c64b10000000ea6adf34100000019005394e100000016538140210000000e7eadc6e10000000bde3ed52100000015034f45810000000a81a977810000001182b7af0100000007e14004010000001edcb0996100000018abbf5c210000000cd9f54f2100000013b2fe784100000009c17cb0810000001208d52e0100000007e1315e010000000d21fcf2010000000540cb94010000000540cb9401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,3,2,63],⟨[0,1],[]⟩⟩,[(25186,.height 6),(13206,.vote 2 3),(4537,.vote 3 4),(57071,.vote 4 5)],0x1000000180a0821010000001539745b010000001435d8650100000011a62b9c8100000013b40a6a0100000010e376a40100000010e376a4010000000e12e2de010000001049a051010000000b424f18010000000b424f18010000000871bb520100000013dce90f81000000110c5549810000000c050410810000000b424f18010000000871bb52010000000d790c8b010000000871bb52010000000871bb520100000005a1278c01000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,0,1,1,3,3,2],⟨[0,1],[]⟩⟩,[(10617,.height 6),(15833,.vote 2 3),(16143,.vote 3 4),(19370,.vote 4 5),(19647,.vote 5 6),(2116,.nested 2 3),(4434,.both 3 4),(5403,.nested 4 5),(6438,.nested 5 6)],0x10000000baa5930c10000000a94f93dc100000006df5b1ea1000000074882e5c1000000069fa4b5010000000639a687b100000004e646d761000000049365abc100000005abf5dd3100000003d011075100000003d02530410000000275916f01000000057426d4410000000362799271000000032cc957a100000001e8230e3100000003624da52100000001e803031100000001e8172c0100000000ef1fd20100000006872a2dc100000005e95a23c1000000038c039dc100000002f4b728b100000001c60635c100000002f48c1c61000000017a417a51000000017a55a341000000009751cb01000000038c12f7c100000001c60e3cc1000000017a6aad310000000097629fc100000001c5eb1881000000009748fd410000000097591e01000000000000000,0xc226100080c984010000,7⟩,
  ⟨⟨[0,0,1,1,3,3,3],⟨[0,1],[]⟩⟩,[(9367,.height 6),(15420,.vote 2 3),(16234,.vote 3 4),(23819,.vote 4 5),(20061,.vote 5 6),(1737,.nested 2 3),(3641,.both 3 4),(4435,.nested 4 5),(5285,.nested 5 6)],0x10000000a14e3f1c1000000096a288021000000064bf04d71000000068fa78f610000000604f869c1000000059ea518010000000488089ad10000000431640a21000000050ea521f1000000037e8f82a1000000037e88dac1000000024f63438100000004a894cee100000002f5c42b1100000002d30129f100000001bf3431e100000002f5eb49f100000001bf4b154100000001bf446d6100000000e992ec0100000004da49e42100000002e95bdf61000000026d22de010000000174ab4621000000026d4069510000000136a034a10000000136998cc1000000007c3d6b8100000002e95436210000000174a39ce10000000136895141000000007c306f210000000174c2e8c1000000007c42bea1000000007c3d6b81000000000000000,0xc5018e24000c01ccc0200800000,7⟩,
  ⟨⟨[0,0,1,1,3,3,5],⟨[0,1],[]⟩⟩,[(5043,.height 6),(7705,.vote 1 2),(21582,.vote 2 3),(20424,.vote 3 4),(22691,.vote 4 5),(19904,.vote 5 6),(521,.both 3 4),(833,.nested 4 5),(1297,.both 5 6)],0x100000005eadeb17100000005657714a10000000495e8a371000000042f262a4100000003c88270510000000350ea4631000000036db3333100000002f360d24100000002aa9cd9a100000002379e94c1000000023a9a227100000001d79c40e100000002041dfcd1000000017bb065410000000194264221000000011bb90de1000000019441b961000000011bcf06e100000001443fc8d100000000dbcd79a100000000b8cc002100000000bff043c1000000006c640981000000005ff8656100000000500299510000000020014da1000000005fec5ae1000000001ff5ca21000000002000c6a1000000000000000,0x4bf346cda8f0417e19552c91738000c0e5c9022943806387490800044002300000000708000000000,11⟩,
  ⟨⟨[0,0,1,1,3,3,7],⟨[0,1],[]⟩⟩,[(6405,.height 6),(18816,.vote 2 3),(19997,.vote 3 4),(29105,.vote 4 5),(23569,.vote 5 6),(414,.both 3 4),(663,.nested 4 5),(1032,.both 5 6)],0x100000007a64885c100000006f7b02f4100000006056ddb610000000577e2604100000005263bada100000004829cb2c1000000049530e0a100000003f3bd744100000003753ebf2100000002d5514b41000000031c3d1481000000028906b9010000000268123bc100000001b7111441000000020f0594a1000000016abb8581000000020eea1d61000000016aa58c8100000001cf56a3810000000137c92b010000000098bdb441000000004c61f341000000003f9b38b10000000019746301000000004c608b410000000019792d4100000000196e30c1000000000000000,0x3df7dfb06aa890986080003b18807bf874717212c406200004e0000000780000000,15⟩,
  ⟨⟨[0,0,1,1,3,3,9],⟨[0,1],[]⟩⟩,[(6179,.height 6),(9315,.vote 1 2),(24577,.vote 2 3),(22646,.vote 3 4),(19724,.vote 4 5),(11736,.vote 5 6),(1422,.nested 2 3),(1422,.nested 4 5),(2980,.both 5 6)],0x100000006d9d8ca410000000643ac2f810000000532a0a00100000004ace4010100000005b5577aa100000004a903928100000004226e0201000000037bd16b81000000025e3b78a10000000192d5a8c100000002e73162a100000001ecd84f8100000002f6d822c100000001c5beaac100000002567ffdc100000001739cfee10000000192dc8b4100000000c778ac4100000001739cfee100000000c394cc8100000002a70448a100000001fc7ac6c10000000175e53641000000013113060100000000fe3d63610000000065aeb68100000000fe45fe810000000065b599010000000065b59901000000000000000,0x1665802401ee33069900c75198c340d348003000000400000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,0,1,1,3,3,11],⟨[0,1],[]⟩⟩,[(7616,.height 6),(22472,.vote 2 3),(20561,.vote 3 4),(28404,.vote 4 5),(17173,.vote 5 6),(922,.nested 2 3),(922,.nested 4 5),(1932,.both 5 6)],0x100000008e12b57c10000000818869c8100000006f817698100000006423b130100000006a1d13b0100000005b5ab288100000005790ec58100000004ade1dc8100000003f4b940e1000000030991a94100000003a27da78100000002dca6ae8100000003f0691741000000025c089541000000027620490100000001d1427981000000030998f4c100000001b72ac5c100000001d1427981000000014d5dd3810000000149a9624100000000c5c8620100000000a4d4b1210000000041eb078100000000a4ddcf810000000041f253010000000041f25301000000000000000,0x64c043000e980074cc30c81a6420100c0000000,7⟩,
  ⟨⟨[0,0,1,1,3,3,13],⟨[0,1],[]⟩⟩,[(212242,.height 6),(429770,.vote 1 2),(1361606,.vote 2 3),(1005864,.vote 3 4),(1138028,.vote 4 5),(834734,.vote 5 6),(5736,.nested 4 5),(12022,.both 5 6)],0x10000010308e05861000000eb92e43e41000000d2a8578ac1000000bb9db11a81000000b9006a1f81000000a18a6e0561000000a337c1dec10000008ba87df6c1000000885c21e19100000071953ae1a100000071953ae1a10000005b80bb37410000007596edbbe1000000473bfa47e1000000473bfa47e10000003027c85bc10000006ffafb31e1000000433a4d09e1000000433a4d09e10000002cf33dc3c100000005e469b1a100000004cec4ab81000000019a3fafc1000000019a454c01000000000000000,0x4412b00000f1a6dc7f34dec7f99747f0ee99a6b83879aac7e05ed1ce9981c3d03b47400006040006000204000f0fffe1fc0000,26⟩,
  ⟨⟨[0,0,1,1,3,3,15,2],⟨[0,1],[]⟩⟩,[(15902,.height 7),(39244,.vote 2 3),(2835,.vote 4 5),(18741,.vote 6 7),(4082,.nested 4 5),(8397,.wait 5 6 5),(10800,.nested 6 7)],0x10000000ee5c40d410000000d054a23210000000c296fb8e10000000aee022c910000000c296fb8e10000000aee022c910000000a4d5ed341000000090763b1210000000968b6587100000007391af72100000007391af72100000005b3cfa4f10000000968b3cec1000000073917eb81000000073917eb8100000005b3cd1b4100000006d7c69701000000048fd74901000000048fd74901000000036bdfa201000000059b7cbc2100000002d9e4837100000002d9e1f9c10000000123f05401000000093212694100000007e390a92100000006bf94d6b100000006bf94d6b1000000059b92b52100000004d8f5087100000003cd49fb2100000003cd49fb2100000002d9f6d2f100000004d8f27ec100000003cd46ef8100000003cd46ef8100000002d9f4494100000002d9fd710100000001b5fe770100000001b5fe77010000000123fefa01000000035397e8b10000000123f9aec10000000123f7a701000000000000000,0x3800000020200010000c0000010000000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,3,15,3],⟨[0,1],[]⟩⟩,[(15198,.height 7),(40799,.vote 2 3),(3622,.vote 4 5),(18134,.vote 6 7),(3901,.nested 4 5),(8025,.wait 5 6 5),(10321,.nested 6 7)],0x10000000dd0779ec10000000c98e8ac210000000bc6cf7ff10000000a995584f10000000bc6cf7ff10000000a995584f100000009efeca5b100000008b85db31100000008fe21eab100000006e74e4f6100000006e74e4f6100000005733fbf1100000008fe18da6100000006e7436f0100000006e7436f01000000057336aec1000000068a471cc1000000045c313d41000000045c313d410000000345264d8100000005733b13c100000002b9a467b100000002b99b57610000000117106e0100000007b11ced11000000069a177b91000000069a177b9100000005732d582100000004a1e032b100000003a21d056100000003a21d056100000002b996ac1100000004a1d7226100000003a212250100000003a212250100000002b98d9bc100000002b98d9bc100000001a2882a4100000001a2882a41000000011705718100000003451ed50100000001170cb1c10000000117057181000000000000000,0xc00000010080002000c00000020000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,0,1,1,3,3,15,5],⟨[0,1],[]⟩⟩,[(7984,.height 7),(31971,.vote 2 3),(13094,.vote 3 4),(16528,.vote 4 5),(6978,.vote 5 6),(11489,.vote 6 7),(159,.successor 3),(2066,.nested 4 5),(4330,.both 5 6),(5402,.nested 6 7)],0x10000000ade23a6210000000a162590c100000008ca32190100000008146f7b810000000602b74781000000053ab9322100000006aaf9280100000005c572af41000000046239dcb1000000040a2726e1000000034b3550e100000003767226c1000000057832f6e1000000040a3ee1e1000000033852a90100000002e2bbff5100000003291e6fa1000000024eeff1a100000001ef7706a100000001bb37354100000002e2c9d2610000000171605551000000017164d1c10000000093be4401000000059d9ba3010000000531b82781000000041220f6010000000376799f4100000002050d38e100000001bb375ac1000000024f024121000000017160555100000000dd9447a10000000093baad4100000001bb4997810000000093c200410000000093c59701000000000000000,0x4000c00080800006000003865810100060040000000000,6⟩,
  ⟨⟨[0,0,1,1,3,3,15,7],⟨[0,1],[]⟩⟩,[(7789,.height 7),(30542,.vote 2 3),(13897,.vote 3 4),(17762,.vote 4 5),(7744,.vote 5 6),(10602,.vote 6 7),(155,.successor 3),(2015,.nested 4 5),(4224,.both 5 6),(5270,.nested 6 7)],0x10000000a9a37b64100000009d71a1b8100000007fc83b7c100000007e1f3f50100000005dd35dbc1000000051a1841010000000635f487c100000005a16a7d810000000446ddf14100000003f0efc8810000000336af1e810000000360da3a010000000555e22de100000003f0e63d6100000003242c2dc100000002d0abd5610000000315624181000000024086118100000001e365bc8100000001b069b70100000002d0bd7c210000000168610801000000016853f5210000000090236a01000000051142e3010000000360dcd58100000001f873d58100000001b06ffc0100000002407ce9c10000000168534c6100000000d82d8881000000009022e30100000001b0742c8100000000902a360100000000901fc081000000000000000,0x8180010100000c0000e0c98108020018020000000000,7⟩,
  ⟨⟨[0,0,1,1,3,3,15,9],⟨[0,1],[]⟩⟩,[(38,.height 5),(17553,.height 7),(44084,.vote 2 3),(3776,.vote 4 5),(6345,.vote 6 7),(2144,.nested 2 3),(4602,.nested 4 5),(8954,.both 5 6),(11801,.nested 6 7),(703,.slope 5 6)],0x10000000d854fc1210000000bd11becc10000000b2827465100000009a1f4c9f10000000f0646e6910000000cc6cb1c910000000be987f92100000009e46a4b210000000824254231000000066d9edc210000000889eb73a1000000063b575f8100000008243e8ba1000000066db316e100000008ab8f56c1000000066db8f97100000005bde3c3e100000003db6823e1000000059840c16100000003db6ad7c1000000066b1c28e10000000336c466510000000336ddafc1000000014921d00100000009e1c2e0810000000846d7fe81000000076994db11000000060908151100000004ae8603a1000000030482d78100000004d029e6c10000000336e4717100000002616c396100000001492737c100000003d8d9ee11000000014914e8410000000149292301000000000000000,0x120004420110086111000400000000000,6⟩,
  ⟨⟨[0,0,1,1,3,3,15,11],⟨[0,1],[]⟩⟩,[(15551,.height 7),(46256,.vote 2 3),(6723,.vote 4 5),(7870,.vote 6 7),(504,.nested 2 3),(4088,.nested 4 5),(8569,.both 5 6),(10440,.nested 6 7)],0x10000000cebd1fa610000000b61c434b10000000b6265994100000009e32861910000000c6c3038810000000b3bab66410000000a547c01510000000923848af10000000782340c1100000006423effb1000000073c2f5fb100000005b63e4891000000078225015100000006422cf2c1000000073c1d52c100000005b62f3dc100000005524cb15100000003bb9399510000000491cf5951000000036d59e0a100000005b62bf91100000002db1f244100000002db1019810000000124742a01000000073c157aa100000005b628b45100000003ced2e1b100000002db1bdf9100000003cec0d4c100000002db0cd4c100000001b6acf0510000000124718ca1000000036d489d410000000124718ca10000000124658401000000000000000,0x240008840110088442000200000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,0,1,1,3,3,15,13],⟨[0,1],[]⟩⟩,[(11649,.height 7),(56835,.vote 2 3),(4219,.vote 4 5),(13382,.vote 6 7),(2463,.nested 4 5),(5162,.both 5 6),(6289,.nested 6 7)],0x10000000a740aed2100000009433bd9810000000934cab65100000007ea3061910000000934cab65100000007ea306191000000083b2f45c100000006e83f8d8100000006a04a8bb1000000056100eae1000000056100eae100000004b724458100000006a050d3810000000561087441000000056108744100000004b72a8d51000000050a8305e10000000397529be10000000397529be1000000031590c3c10000000413f4c241000000025b8fd8d1000000025b9620a10000000132b3a001000000042a5e07310000000370c81ef100000001b863358100000001b8697d5100000000b02983c1000000021076950100000000b025da4100000000b02ae081000000000000000,0x440011040830422110060001000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,3,15,15],⟨[0,1],[]⟩⟩,[(11063,.height 7),(55950,.vote 2 3),(4598,.vote 4 5),(1248,.vote 5 6),(15126,.vote 6 7),(2127,.nested 4 5),(4458,.both 5 6),(5431,.nested 6 7)],0x10000000a4eedb721000000092b006981000000092622405100000007fb783f91000000092622405100000007fb783f9100000007f3b978010000000700047fc1000000069e78b23100000005750ffee100000005750ffee100000004d78781c1000000069e7a4a0100000005515d484100000005515d484100000004a1fa2991000000052356a86100000003a965ba6100000003a965ba61000000031ca598c100000003cd5350410000000250fe92d10000000251002aa100000001424400010000000363c12f3100000001b1dd81c1000000017c50299100000000981d98c100000001c8650d0100000000982142410000000098228881000000000000000,0x22000841020c01884c0060081202030000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,3,15,19],⟨[0,1],[]⟩⟩,[(2889,.height 5),(2889,.height 6),(2889,.height 7),(26383,.vote 2 3),(23375,.vote 3 4),(23076,.vote 4 5),(12126,.vote 5 6),(6373,.vote 6 7)],0x10000000aa79d0b0100000009afa60a0100000008b7af090100000007bfb80801000000076d105d010000000675195c0100000006c7c1070100000005cfca06010000000553ce858100000004852b5a0100000004852b5a0100000003dfdc0401000000043283af0100000002e7e5030100000002e7e50301000000024295ad0100000003dfdc040100000002953d580100000002953d580100000001efee020100000002953d5801000000019d46570100000000f7f7010100000000a54f560100000002be912d81000000024295ad01000000024295ad0100000001efee0201000000019d46570100000000f7f7010100000000f7f7010100000000a54f560100000000a54f5601000000000000000,0x120000000000080000000,6⟩,
  ⟨⟨[0,0,1,1,3,3,15,23],⟨[0,1],[]⟩⟩,[(2360,.height 5),(2360,.height 6),(2360,.height 7),(26275,.vote 2 3),(22758,.vote 3 4),(24507,.vote 4 5),(12957,.vote 5 6),(6423,.vote 6 7)],0x100000008b42a280100000007e99ab001000000071f0b380100000006547bc0010000000610f6980100000005466720010000000589ec480100000004bf5cd001000000045a15140100000003b148300100000003b1483001000000032a3de001000000036dc30801000000025fae6801000000025fae680100000001d8a41801000000032a3de001000000021c294001000000021c29400100000001951ef001000000021c294001000000015199c80100000000ca8f780100000000870a500100000001d8a4180100000001951ef00100000000ca8f780100000000870a500100000000870a5001000000000000000,0x8000000000000000012040004000020020000001000000000,6⟩,
  ⟨⟨[0,0,1,1,3,3,15,27],⟨[0,1],[]⟩⟩,[(2709,.height 5),(2709,.height 6),(2709,.height 7),(28886,.vote 2 3),(18123,.vote 3 4),(24850,.vote 4 5),(14340,.vote 5 6),(5675,.vote 6 7)],0x100000009fdab2f010000000915274201000000082ca3550100000007441f680100000006f69e1901000000060e1a2c01000000065b9b7b010000000573178e0100000004fed59781000000043d125201000000043d12520100000003a20fb40100000003ef91030100000002b98bc70100000002b98bc701000000021e89290100000003a20fb401000000026c0a7801000000026c0a780100000001d107da01000000026c0a78010000000183868b0100000000e883ed01000000009b029e01000000021e89290100000001d107da0100000000e883ed01000000009b029e01000000009b029e01000000000000000,0x24000002000004a2000000008000000001800000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,0,1,1,3,3,15,31],⟨[0,1],[]⟩⟩,[(1984,.height 5),(1984,.height 6),(2172,.height 7),(23693,.vote 2 3),(18622,.vote 3 4),(28877,.vote 4 5),(15657,.vote 5 6),(7010,.vote 6 7)],0x1000000079717a40100000006e76cf0010000000637c23c010000000588178801000000054f544801000000049fa9940100000004d86cd4010000000428c2200100000003d39d40010000000340542c010000000340542c0100000002c96cb801000000030cf1e001000000021f22f801000000021f22f80100000001a83b840100000002cecdac0100000001e0fec40100000001e0fec401000000016a17500100000001d63cdc01000000012942a20100000000ba6c9c01000000007c486801000000015493800100000000718680010000000071868001000000000000000,0x200091000000000000201000200482010000800000801040000010000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,3,15,35],⟨[0,1],[]⟩⟩,[(8678,.height 6),(12149,.height 7),(35795,.vote 2 3),(7594,.vote 3 4),(25371,.vote 4 5),(6942,.nested 4 5),(3471,.successor 5)],0x10000001474ab288100000012b5c333010000000f67e4f6810000000e1a6097810000000ee588e4810000000d411c79810000000c69f213c10000000aab0a1e410000000a5850c0010000000867c19c010000000867c19c0100000006773278010000000f2763c7810000000bd70d18c10000000aab0a1e4100000008ba792581000000083e6059010000000677327801000000067732780100000004d965da0100000006c9edab0100000002e8d6b60100000004d95cb24100000001f08f24010000000aca238b4100000007506b99810000000677277b8100000004d95cb24100000004d965da0100000002e8d6b60100000002e8d6b60100000001f08f240100000001f087d101000000000000000,0x600080c00000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,3,15,39],⟨[0,1],[]⟩⟩,[(7772,.height 6),(10880,.height 7),(34181,.vote 2 3),(9244,.vote 3 4),(28597,.vote 4 5),(6217,.nested 4 5),(3109,.successor 5)],0x1000000136da7014100000011dd6e57010000000df5fdc5c10000000ce74842410000000d574eb9c10000000bdecf2e410000000b1e15b7a1000000098ddd0d61000000098de71f8100000007870fa30100000007a4b4810100000005ca5a6c010000000ea3e0c9810000000ae05cefa10000000a34858ac100000007d114004100000007d1247b0100000005ca4e370100000006146929810000000457b8d4810000000614707c81000000029b0c29010000000457ab18e100000001bca9020100000006d2ccc9410000000457bd6861000000029b137c0100000001bcb7a80100000001bcacab81000000000000000,0x60040300000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,3,15,43],⟨[0,1],[]⟩⟩,[(11843,.height 6),(16581,.height 7),(41565,.vote 2 3),(3059,.vote 4 5),(12292,.nested 2 3),(448,.successor 3),(9475,.nested 4 5),(4737,.successor 5)],0x100000015f644b86100000013f915c4a10000000ec0ed30410000000db1ddb58100000018e879904100000015e9828bc100000010c44828610000000e6f2de1a10000000e7b5a850100000008668e7b010000000f323f520100000008b0bb40010000001223fe9c210000000bdcbf3a01000000136cfeda610000000bcbb8b4c10000000ca63c098100000006916159810000000cb280e8010000000684976c810000000943e35e8100000003f8857e01000000069e47a82100000002a5b818010000000cd4a969c1000000069e3558a10000000767af690100000002a5a9720100000002a5b46e81000000000000000,0x20084000100000000,5⟩,
  ⟨⟨[0,0,1,1,3,3,15,47],⟨[0,1],[]⟩⟩,[(9908,.height 6),(13871,.height 7),(48434,.vote 2 3),(874,.vote 3 4),(5116,.vote 4 5),(9908,.nested 2 3),(7926,.nested 4 5),(3963,.successor 5)],0x100000012a5803c4100000010ee1e8bc10000000cb1db22810000000bcf13b70100000014e2352681000000125cd64e810000000e2c6293c10000000c2e22cc410000000c11d31e0100000007163580010000000cbbe822010000000761cd10010000000f6142d7c10000000a42380301000000101ffbea8100000009f7303f810000000a84f76a01000000058959cc010000000a84f76a01000000058959cc0100000007c04331010000000352691401000000058950a4410000000236f0b801000000058950a4410000000236f0b8010000000236e96501000000000000000,0x200000400000000,6⟩,
  ⟨⟨[0,0,1,1,3,3,15,51],⟨[0,1],[]⟩⟩,[(9189,.height 6),(9189,.height 7),(42540,.vote 2 3),(10687,.vote 3 4),(28395,.vote 4 5)],0x100000011754a2f010000000f677db1010000000d59b133010000000b4be4b5010000000cf0884d010000000af442a0010000000ac871958100000008baa517810000000af442a00100000008e676220100000008e676220100000006d8a9a4010000000d59b13301000000093e18370100000008e676220100000006d8a9a40100000008baa5178100000006d8a9a40100000006d8a9a40100000005227f3b0100000005227f3b010000000314b2bd010000000314b2bd01000000020dcc7e0100000005227f3b010000000314b2bd010000000314b2bd01000000020dcc7e01000000000000000,0x1000020000002000000400000,6⟩,
  ⟨⟨[0,0,1,1,3,3,15,55],⟨[0,1],[]⟩⟩,[(8423,.height 6),(8423,.height 7),(43117,.vote 2 3),(12426,.vote 3 4),(27612,.vote 4 5)],0x10000001000ba35010000000e1ec26b010000000c3ccaa1010000000a5ad2d7010000000bdc65df010000000a0a7ee00100000009e254e48100000008005d1a810000000a5ad2d70100000008288716010000000848a8ac0100000006468f4c010000000c3ccaa1010000000878db0d010000000848a8ac0100000006468f4c010000000878db0d0100000006468f4c010000000696e3430100000004b4eb790100000004b4eb790100000002d2f3af0100000002d2f3af0100000001e1f7ca0100000002d2f3af0100000001e1f7ca01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,0,1,1,3,3,15,59],⟨[0,1],[]⟩⟩,[(11857,.height 6),(11857,.height 7),(33111,.vote 2 3),(31318,.vote 4 5),(11857,.nested 2 3)],0x100000012ea878fa10000001098dfda610000000c74c6a9010000000b0aedd9010000001555a0838100000011e3a008810000000de9ee3f810000000b4377b9810000000e719f8d81000000087b14e0010000000f3d29828100000008d58b14010000000e719f8d81000000087b14e0010000000f3d29828100000008d58b14010000000c96b2fc8100000006a0284f010000000cb2f7ecc100000006a0284f0100000006a0284f0100000003f9b1c90100000003f9b1c90100000002a67686010000000749c5f08100000002a6768601000000000000000,0x80204000002008000004000000,6⟩,
  ⟨⟨[0,0,1,1,3,3,15,63],⟨[0,1],[]⟩⟩,[(10815,.height 6),(10815,.height 7),(35203,.vote 2 3),(32352,.vote 4 5),(10815,.nested 2 3)],0x10000001140f71a610000000f237b1ba10000000b5c8b67010000000a127f37010000001375a7f48100000010512a3f810000000cb0e7f8810000000a46111e810000000d2cac8a8100000007bc4920010000000de6536581000000080ecc2c010000000d2cac8a8100000007bc4920010000000de6536581000000080ecc2c010000000b7b7c8b81000000060b1921010000000b7b7c8b81000000060b192101000000060b19210100000003a042470100000003a0424701000000026ad6da01000000026ad6da01000000000000000,0x1020000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,3,15,79],⟨[0,1],[]⟩⟩,[(19669,.height 7),(56036,.vote 2 3),(6112,.vote 4 5),(5948,.nested 4 5),(12235,.wait 5 6 5)],0x10000000fed7515f10000000e0619ba910000000e441499f10000000c5cb93e910000000e441499f10000000c5cb93e910000000d6f645bf10000000b880900910000000942a1e4110000000803972c410000000803972c41000000072ee6ee410000000942a86d8100000008039c670100000008039c6701000000072eec2901000000065a2d450100000004b0ccc90100000004b0ccc90100000003dc1c8b010000000bba29d22100000007929a86910000000792a110010000000465781e0100000004fc42f08100000001a969e74100000001a96f2201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,3,15,95],⟨[0,1],[]⟩⟩,[(9336,.height 7),(51629,.vote 2 3),(18172,.vote 4 5),(20756,.vote 5 6),(107,.both 5 6)],0x10000000a65595931000000095a780b21000000095ba97cc10000000850c82eb1000000095ba97cc10000000850c82eb1000000085484ad810000000749dcf9610000000743cf0741000000063a1f2ad1000000063a1f2ad10000000532c0c1a1000000073b97cbf1000000052c99cc41000000052c99cc41000000042554665100000006338c94f100000004237626f100000004237626f1000000031ba489e10000000331bf2eb100000002235afbc1000000032150b801000000021635d00100000000069295e1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,3,3,15,111],⟨[0,1],[]⟩⟩,[(25917,.height 7),(51869,.vote 2 3),(14809,.nested 4 5),(7405,.successor 5)],0x10000001760f867a100000015b9428e61000000144680ebc1000000129ecb1281000000144680ebc1000000129ecb12810000001234db5241000000108d2579010000000e7b7fdf810000000a583fa9010000000a583fa90100000008469a0f8100000013a774ac61000000108d048381000000108d0483810000000dcad1c5410000000c69cba001000000084687c001000000084687c0010000000634e5d0010000000dcae2dc410000000634f476010000000a581bf461000000042343e001000000042338e381000000000000000,0x1000000,5⟩,
  ⟨⟨[0,0,1,1,3,3,15,127],⟨[0,1],[]⟩⟩,[(22341,.height 7),(40487,.vote 2 3),(37172,.vote 4 5)],0x10000001678a1570100000013f972f80100000013f972f801000000117a44990100000013f972f801000000117a449901000000117a4499010000000efb163a01000000117a4499010000000c7be7db010000000c7be7db0100000009fcb97c01000000117a4499010000000c7be7db010000000c7be7db0100000009fcb97c010000000efb163a0100000009fcb97c0100000009fcb97c01000000077d8b1d010000000c7be7db01000000077d8b1d01000000077d8b1d0100000004fe5cbe01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,3,19],⟨[0,1],[]⟩⟩,[(29,.height 5),(10088,.height 6),(32811,.vote 2 3),(51591,.vote 3 4),(5408,.vote 5 6),(23,.nested 2 3),(49,.both 3 4)],0x10000000a254fea0100000009043ba9e100000007e1e3a9c100000006c16acb9100000005e2288d8100000004c164201100000005dc668dc100000004bc74b29100000003c5c0607100000003bff1e79100000003bfd2b8c100000003bbb5dd8100000007e1945aa1000000059f992ce100000003635ffee1000000035f4323a100000002499c91e10000000244a0ab41000000024487b90100000002413d700100000000085d793100000000043106810000000004216f210000000001a8ce010000000005085fc10000000001b19da10000000001a52481000000000000000,0x2aa91c008a769a20f0001000000000,8⟩,
  ⟨⟨[0,0,1,1,3,3,23],⟨[0,1],[]⟩⟩,[(7,.height 5),(7142,.height 6),(16305,.vote 1 2),(32911,.vote 2 3),(41362,.vote 3 4),(2268,.vote 5 6),(6,.both 3 4)],0x10000000727193101000000065a96cfc1000000058dcb6aa100000004c1783641000000058d87e23100000003f4ce183100000003f4b346e10000000328599cc10000000329c82451000000025d1020710000000328ab0b01000000025c22340100000005961f66c100000003fd6757410000000330f07e310000000264af47c10000000265ec9661000000019967d781000000026500b6010000000198ab24010000000000f61cb10000000000668a0100000000005e59c1000000000000000,0x404d8d3862b5348e00000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,0,1,1,3,3,27],⟨[0,1],[]⟩⟩,[(5,.height 5),(7015,.height 6),(16192,.vote 1 2),(40445,.vote 2 3),(34262,.vote 3 4),(2077,.vote 5 6),(4,.nested 2 3)],0x100000006f91b4e0100000006304a9d010000000567554d01000000049e8bef0100000003d6eedc01000000030df2390100000003d5ee8301000000030d167f01000000049e9a9501000000030cdbe7010000000244f5960100000002443e7b01000000057cbbd10100000003eb466101000000025ad14a01000000025a1a2f0100000003eb5507010000000259df97010000000191f94601000000019166ca010000000000b71b010000000000493e010000000000493e01000000000000000,0x408a6841a29a68414240030000000000,6⟩,
  ⟨⟨[0,0,1,1,3,3,31,2],⟨[0,1],[]⟩⟩,[(19438,.height 7),(39654,.vote 2 3),(21867,.vote 6 7),(4239,.wait 5 6 5),(11840,.nested 6 7),(2962,.slope 5 6)],0x1000000122b385bb10000000fb5c8bfd10000000e4a429bc10000000c895248310000000e4a429bc10000000c895248310000000c007806410000000a3467ca610000000e02fe98d10000000a3467ca610000000a3467ca6100000007aa0fee510000000be37fbe01000000087deb7001000000087deb700100000006cb2149010000000a30b5970100000006cb21490100000006cb2149010000000518572201000000043ef263d100000001b2c2d40100000009ad6a37b100000008115c05d10000000697a862310000000697a86231000000051c1f4e610000000737f348d1000000051c1f4e61000000051c1f4e61000000036b28dc510000000518746e010000000365a2f4010000000365a2f401000000028c3a3701000000043f0bb101000000028c3a3701000000028c3a370100000001b2d17a0100000001b2cbe241000000000000000,0x3000000001001000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,3,31,3],⟨[0,1],[]⟩⟩,[(18843,.height 7),(39460,.vote 2 3),(23254,.vote 6 7),(4253,.wait 5 6 5),(11473,.nested 6 7),(2718,.slope 5 6)],0x100000010fa88de910000000f3ce82ab10000000de1a85c710000000c2e6629610000000de1a85c710000000c2e6629610000000baae76ec100000009ed46bae10000000d972f59f100000009ed46bae100000009ed46bae1000000077a2e2d510000000b880be081000000083c9a3f01000000083c9a3f010000000696e16e4100000009e2530fc10000000696e16e410000000696e16e4100000004f1289d81000000041e48347100000001a5b6fc0100000007d330bcb1000000066a65b761000000066a65b76100000004fc21c6e100000007005369f100000004fc21c6e100000004fc21c6e1000000035be4b75100000004f12ff081000000034b754b01000000034b754b01000000027897f841000000041e529dc1000000027897f841000000027897f84100000001a5baa58100000001a5b5fac1000000000000000,0x180000000040020000000000,5⟩,
  ⟨⟨[0,0,1,1,3,3,31,5],⟨[0,1],[]⟩⟩,[(10890,.height 7),(34147,.vote 2 3),(29738,.vote 3 4),(14584,.vote 6 7),(2656,.wait 5 6 5),(6625,.nested 6 7),(1361,.slope 5 6)],0x10000000a7f58bfa1000000094ee8b5a1000000094f1d974100000007dd535e0100000007dc1ef391000000068bf317a1000000072890778100000005c8bdb0c10000000766dc862100000005c8bdb0c1000000055a2ca3010000000462e848e1000000074170c2c100000005b82a0cc1000000044dad1d2100000003d01ddd41000000055964934100000003d01ddd4100000003715863c100000002dc17c581000000026231b50100000000f40b96010000000504e97441000000040d25060100000003d267ea8100000002ec9aeec100000002ec9aeec10000000200cb51e10000000262017fc1000000016e00e641000000016e00e64100000000f400998100000000f41c2e01000000000000000,0x20000000040000020000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,3,31,7],⟨[0,1],[]⟩⟩,[(3068,.height 5),(8885,.height 7),(33463,.vote 2 3),(35015,.vote 3 4),(13752,.vote 6 7),(4524,.nested 6 7),(1294,.slope 5 6)],0x10000000b02ec498100000009acf1e681000000094a65a101000000080ac37501000000084b32ede100000006e38618e1000000072469bb0100000005eecb090100000007b9de3a8100000005eecb090100000005a34a6c01000000048335a481000000078b974e0100000005d93b0401000000048ecbf38100000003e6275801000000059883a20100000003e627580100000003a56ff60100000002ec9d8201000000026feae68100000000f989d60100000004249c1d0100000003022d870100000003022d870100000002135d0d81000000026fd8970100000001764ec10100000001764ec10100000000f989d60100000000f9987c01000000000000000,0x8000000200040000020000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,0,1,1,3,3,31,9],⟨[0,1],[]⟩⟩,[(3451,.height 5),(17407,.height 7),(48890,.vote 2 3),(10953,.vote 6 7),(5344,.nested 2 3),(9650,.nested 6 7),(4306,.slope 5 6)],0x10000000f5161e6c10000000d22da80c10000000bb407084100000009f82b1a41000000112be3e6810000000e328ec7010000000c54c4530100000009bafe17810000000bd5f7630100000007ff297c810000000b3939a781000000072137dc0100000009ab2479810000000680733e410000000a8907740100000006ef64bb81000000086da79e810000000533902081000000086da04b8100000005338c77010000000455a5d30100000001bbdbee010000000a3c742e8100000008210d0601000000064342920100000004876a4d810000000605a5dd8100000002cb920901000000055573aa010000000299bee8810000000417fa788100000001bbd49b0100000001bbdbee01000000000000000,0x8000000800600100200200000000000,6⟩,
  ⟨⟨[0,0,1,1,3,3,31,11],⟨[0,1],[]⟩⟩,[(3291,.height 5),(15221,.height 7),(56708,.vote 2 3),(12849,.vote 6 7),(8354,.nested 6 7),(3576,.slope 5 6)],0x10000000efb85ebc10000000ce9e3fbc10000000c928817810000000a76f0b7410000000cce48b9010000000b0c524b010000000a94d1080100000008beefb9810000000b7ed9240100000008476e768100000008beefb98100000006718d28010000000993ae9d81000000071739e04100000007ac9b74010000000623b04b81000000084684168100000005ac2f08810000000623b04b81000000049ac5230100000003d6550d010000000188eed20100000005ad0e6c0100000004242343810000000424234381000000029b381b010000000311cefe01000000024d5b3e81000000024d5b3e810000000188e77f010000000188eed201000000000000000,0x4000000200c001004010000000000,5⟩,
  ⟨⟨[0,0,1,1,3,3,31,13],⟨[0,1],[]⟩⟩,[(9137,.height 7),(37313,.vote 2 3),(25194,.vote 3 4),(6470,.vote 4 5),(13058,.vote 6 7),(3300,.wait 5 6 5),(5528,.nested 6 7)],0x10000000aa72a204100000009aa9be0c100000008ce29f78100000007c24440c100000007861031410000000678b09f4100000006c9d3854100000005a5bb33c100000005e235b8c100000004bfc7e48100000004bfc7e4810000000408a740c100000005d61cad0100000004881dbf0100000003a5cf2d01000000033a1ed1010000000439099b0100000002eb0aad0100000002eb0aad01000000026b95480100000002044f6a4100000000ce82360100000003f709ce01000000033a329781000000020461b9c10000000135d94a0100000000ce90dc0100000000ce8a1f01000000000000000,0x4000200602220300100000000,6⟩,
  ⟨⟨[0,0,1,1,3,3,31,15],⟨[0,1],[]⟩⟩,[(8917,.height 7),(32895,.vote 2 3),(33157,.vote 3 4),(4703,.vote 4 5),(11713,.vote 6 7),(3221,.wait 5 6 5),(5395,.nested 6 7)],0x100000009db22725100000008e4a940b1000000085113573100000007927a6a91000000072d825c310000000629513aa10000000652d739310000000582f491d100000005bde5453100000004a27f162100000004a27f162100000003efc9679100000005b20aaac1000000046c1d2ac1000000038f449b6100000003262faac1000000041ef0164100000002d902964100000002d9029641000000025ca2608100000001f7e82df100000000c987cc010000000326590aa100000001f7f5e991000000012e5c2cc100000000c992c88100000000c99858c1000000000000000,0x200000200020208080200200000000,6⟩,
  ⟨⟨[0,0,1,1,3,3,31,19],⟨[0,1],[]⟩⟩,[(6997,.height 5),(12594,.height 7),(22479,.vote 2 3),(35338,.vote 3 4),(4467,.vote 6 7),(6486,.nested 2 3),(6041,.both 3 4),(5597,.nested 6 7)],0x10000000eb273f0810000000cc9bf7ea10000000a89a239e100000008f58d7bf10000000d419736710000000b39844e7100000009404f391100000007c9581c610000000e615f9fa100000009dc3529c10000000c04d7824100000007c94f79c10000000999259d410000000638ea8b010000000808e3336100000004a899adc10000000a689bc6d1000000063607f5d1000000081156324100000004a893fce100000003e8edcb0100000001905f1e0100000008e933ebd100000005366d63d10000000753ba284100000003e8e00f6100000005b89fa20100000002586fbee10000000428686741000000019054218100000001905f1e01000000000000000,0x200020000000000,5⟩,
  ⟨⟨[0,0,1,1,3,3,31,23],⟨[0,1],[]⟩⟩,[(114,.height 5),(114,.height 6),(7206,.height 7),(35655,.vote 2 3),(36155,.vote 3 4),(3385,.vote 5 6),(17371,.vote 6 7)],0x10000000904968901000000082fe64b010000000762472201000000068d0bbb0100000006e25c8d010000000606b307c1000000061eaae5010000000549faa701000000068d0bbb010000000549faa7010000000549faa70100000004754a69010000000756519c0100000005b3770c0100000004e209c40100000004109c7c0100000005b3770c0100000004109c7c0100000004109c7c01000000033f2f340100000001a9607c01000000019c54a4010000000016d4ba01000000001391c4010000000009c8e201000000000685ec01000000000685ec01000000000000000,0x40c1890100000000000,6⟩,
  ⟨⟨[0,0,1,1,3,3,31,27],⟨[0,1],[]⟩⟩,[(4400,.height 5),(6799,.height 6),(5599,.height 7),(29276,.vote 2 3),(42110,.vote 3 4),(4608,.vote 6 7),(5652,.nested 2 3),(357,.both 3 4),(1200,.slope 5 6)],0x10000000d4ffd85210000000b9952c84100000009ee9a36a100000008ab0493710000000dcf4cc4010000000b89fba481000000097378a9c1000000079dd75dd1000000095acf83d1000000065431b7d1000000098b8fc20100000005ec20a98100000009038a6ea1000000062eee406100000008238e9da100000004ee95482100000006bb909a4100000003d4074c210000000695c59e0100000003c121ce01000000032103d0810000000140609a0100000005ca6df40100000002cb2f28810000000374d41d010000000140609a0100000001406f4001000000000000000,0x2000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,0,1,1,3,3,31,31],⟨[0,1],[]⟩⟩,[(4516,.height 5),(5097,.height 6),(4807,.height 7),(24216,.vote 2 3),(49480,.vote 3 4),(6787,.vote 6 7),(4807,.nested 2 3),(291,.slope 5 6)],0x10000000b7b6ecfe10000000a0141752100000008983db80100000007853601010000000c14455f010000000a1506b8b1000000085c9e0c0100000006c00ed00100000007db320721000000055f26930100000008512f6941000000054a68840100000007c9f9c381000000055f269301000000070cf565a1000000044c262f0100000005a3ea5581000000033917250100000005a3f8fb8100000003391e780100000002afa5990100000001130f0a01000000029ac2eb01000000011300640100000001130f0a01000000000000000,0x400000000040000000,6⟩,
  ⟨⟨[0,0,1,1,3,3,31,35],⟨[0,1],[]⟩⟩,[(9998,.height 6),(9998,.height 7),(41892,.vote 2 3),(8155,.vote 3 4),(29958,.vote 4 5)],0x1000000145cbdab810000001220a697810000000f6fe703010000000da8786f810000000e869602010000000c4a7eee010000000c4a7eee010000000a0e67da010000000beb25c00100000009af0eac0100000009af0eac010000000772f798010000000bbb792901000000097f62150100000008f05c50010000000772f79801000000097f6215010000000772f798010000000772f79801000000059639b201000000035a229e01000000023c17140100000007d250c601000000059639b20100000004782e2801000000035a229e01000000059639b201000000035a229e01000000035a229e01000000023c171401000000000000000,0x30004080000040000000000,5⟩,
  ⟨⟨[0,0,1,1,3,3,31,39],⟨[0,1],[]⟩⟩,[(8595,.height 6),(8595,.height 7),(41727,.vote 2 3),(9599,.vote 3 4),(31484,.vote 4 5)],0x100000011f053fc81000000100484aa810000000d8f64c2010000000c2ce606810000000c7cc395010000000a90f443010000000a90f4430100000008a524f1010000000a90f4430100000008532d0e010000000873f69c0100000006675dbc010000000a90f44301000000082a311c810000000873f69c0100000006675dbc0100000008a524f10100000006675dbc0100000006b9559f0100000004cd864d0100000002e1b6fb0100000001ebcf520100000004cd864d0100000002e1b6fb0100000002e1b6fb0100000001ebcf5201000000000000000,0x1000080000040000000,5⟩,
  ⟨⟨[0,0,1,1,3,3,31,43],⟨[0,1],[]⟩⟩,[(12713,.height 6),(12713,.height 7),(33175,.vote 2 3),(28686,.vote 4 5),(12713,.nested 2 3)],0x10000001448211ea100000011cb9dbb610000000d5afc41010000000bef43760100000017cc57484100000014119233610000000fa0f0b9010000000cc97f23010000000f7c9171810000000917d1e0010000001056cd1e810000000978cff4010000000f7c9171810000000917d1e00100000010844437e10000000978cff4010000000d7f5b8881000000071a9bf7010000000d9daaeec1000000071a9bf70100000004432a610100000002d77196010000000a1f84a66100000004432a610100000007d0785c8100000002d7719601000000000000000,0x101000800400000400000,5⟩,
  ⟨⟨[0,0,1,1,3,3,31,47],⟨[0,1],[]⟩⟩,[(10735,.height 6),(10735,.height 7),(34892,.vote 2 3),(32904,.vote 4 5),(10735,.nested 2 3)],0x100000011204ad8610000000f06d03da10000000b470797010000000a13e61a01000000141870edc100000010f23905a10000000d32705f010000000acc2d65010000000d13b9d28100000007ada320010000000dcc011d8100000007ff89ec010000000d13b9d28100000007ada320010000000dcc011d8100000007ff89ec010000000b65be238100000005ffa771010000000b65be238100000005ffa771010000000399647701000000026642fa010000000399647701000000026642fa01000000000000000,0x1010200800208000001000000,6⟩,
  ⟨⟨[0,0,1,1,3,3,31,51],⟨[0,1],[]⟩⟩,[(12042,.height 6),(12042,.height 7),(15954,.vote 2 3),(31453,.vote 3 4),(2126,.vote 6 7),(459,.successor 1),(13421,.nested 2 3),(12502,.both 3 4)],0x100000013c090bf9100000011b13912110000000c96833b810000000b403dc11100000010b4993f210000000f5c2e09c10000000a43a98fa100000008eb31368100000014b14d5d810000000c051bb0010000000fdcaa07810000000935a792010000001086aa514100000009fb6b5e410000000dbb5eba0100000007301e44c100000010d6d9774100000009727919610000000dd26a59c10000000715dc2501000000040992ba0100000002b10c7c010000000a7a8e0b0100000004099137c100000007c984938100000002b10c7c01000000000000000,0x10000802000002000,6⟩,
  ⟨⟨[0,0,1,1,3,3,31,55],⟨[0,1],[]⟩⟩,[(10243,.height 6),(10243,.height 7),(20966,.vote 2 3),(32755,.vote 3 4),(3354,.vote 6 7),(391,.successor 1),(11415,.nested 2 3),(10633,.both 3 4)],0x1000000110f840cb10000000f4ef57d910000000af79ccdc100000009d461e7d10000000e6af024f10000000d45d06be100000008f04ea87100000007cb35e2c100000011b3f9c0810000000a4d76cda10000000d7df4a5810000000801a7ea010000000e510c99a100000008c01979e10000000bf09751c1000000065f9d3ea10000000e9dc38f110000000861953c110000000bc3c8d8810000000649360201000000036f29eb01000000024a1bf201000000036f22f7a1000000024a1bf201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,3,31,59],⟨[0,1],[]⟩⟩,[(10610,.height 6),(10610,.height 7),(28288,.vote 2 3),(17268,.vote 3 4),(11223,.vote 4 5),(11390,.nested 2 3),(10610,.both 3 4)],0x100000012a0a4cd8100000010bf9ff5410000000bf1d8dfe10000000b0539f5c10000000f20886ba10000000e33e981810000000992bf5ea10000000879811741000000125c274fc10000000a6f44c1810000000ddaaac70100000007e7b268010000000e6084094100000008a61e09c10000000bd4cd9581000000061a652b410000001039c1dd81000000084cdf4f410000000b9e270e8100000005edc5ce01000000038ea9e201000000025f1bec0100000006bd570301000000025f1bec01000000000000000,0x200,5⟩,
  ⟨⟨[0,0,1,1,3,3,31,63],⟨[0,1],[]⟩⟩,[(9586,.height 6),(9586,.height 7),(18515,.vote 2 3),(22495,.vote 3 4),(19941,.vote 4 5),(10290,.nested 2 3),(9586,.both 3 4)],0x100000010d471ec810000000f21d86b410000000acac467e100000009f4fbbdc10000000daabb91a10000000cd4f2e78100000008a6381ea100000007a81e97410000001096916dc1000000096d81b1810000000c84512d0100000007246268010000000cfd547f4100000007d077d1c10000000ab06efb8100000005839aab410000000ea8e5d381000000077fd617410000000a5fcd4101000000055b49ce010000000336c5e201000000022483ec01000000022483ec01000000000000000,0x80000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,0,1,1,3,3,31,95],⟨[0,1],[]⟩⟩,[(14603,.height 7),(43815,.vote 2 3),(34550,.vote 3 4),(5777,.wait 5 6 5),(1254,.slope 5 6)],0x10000000c16d5c3510000000a848b10310000000a8481148100000008d345183100000009f93b11e10000000866f05ec100000009209815e1000000078e4d62c100000008d3451831000000078e4d62c1000000078e4d62c10000000638f0d4a1000000078e40750100000005dcfa7d010000000504578101000000042bb4850100000005dcfa7d01000000042bb48501000000042bb48501000000035311890100000006322489b1000000034397220100000001b152e5c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,3,31,127],⟨[0,1],[]⟩⟩,[(19474,.height 7),(55468,.vote 2 3),(25058,.vote 3 4)],0x100000015c38e5c01000000139666860100000011693eb0010000000f3c16da010000000f3c16da010000000d0eef04010000000d0eef04010000000ae1c72e010000000f3c16da010000000ae1c72e010000000ae1c72e0100000008b49f580100000011693eb0010000000d0eef04010000000ae1c72e0100000008b49f58010000000d0eef040100000008b49f580100000008b49f580100000006877782010000000687778201000000045a4fac01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,3,35],⟨[0,1],[]⟩⟩,[(30594,.height 6),(8839,.successor 1),(13362,.gap 2 5),(8870,.both 3 4),(3839,.gap 3 5),(17264,.nested 4 5),(17232,.successor 5)],0x100000014ce54de8100000014edb6bb410000000ef0c574810000000df4c073610000000ef0d4e8c10000000df4d3c4b100000008f7ac10c100000007fac191a1000000106cf861b100000009f47122a100000009f4885101000000047acffc0100000014e7f27fa10000000d708382410000000d709ab0a10000000777720c310000000d7084b7a100000007775fbcb10000000777730e0100000002fc946c010000000d7083824100000007775ebae10000000777720c3100000002fc939dc100000007775fbcb100000002fc84f7c100000002fc946c01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,3,3,39],⟨[0,1],[]⟩⟩,[(25813,.height 6),(4114,.vote 2 3),(20473,.vote 4 5),(2756,.successor 1),(13778,.both 3 4),(22044,.nested 4 5),(11022,.successor 5)],0x100000014f2a8ef610000001471f3f4a100000011e001e0e10000001169abeda10000000cea80f6a10000000c9b9dc5410000000b435471a10000000af47140410000000e279179b10000000b0521d4e1000000069cb2140100000004f5858f0100000013318280e10000000ee06cc5c10000000b050bdbe10000000843c67b910000000b7ad5aae10000000843d8cb1100000004f5858f01000000034e590a010000000843c0ada1000000034e45bf41000000034e546541000000000000000,0x480000,4⟩,
  ⟨⟨[0,0,1,1,3,3,43],⟨[0,1],[]⟩⟩,[(30711,.height 6),(2546,.vote 4 5),(1265,.successor 1),(14657,.nested 2 3),(13654,.both 3 4),(24778,.nested 4 5),(12389,.successor 5)],0x100000018cc707b210000001837eba421000000103d78fa310000001019442db10000001644e20f41000000162ba262510000000e1423b3c10000000deff3122100000010619a74710000000830d3c3310000000da6946d41000000062497020100000016863210310000000da6b02581000000126db60f610000000a3cfcf1710000000da69e26a100000006249f57c10000000a3cedf261000000041864ac010000000a3cef35d1000000041865aec1000000041859af81000000000000000,0x8,4⟩,
  ⟨⟨[0,0,1,1,3,3,47],⟨[0,1],[]⟩⟩,[(26898,.height 6),(12131,.vote 3 4),(24132,.vote 4 5),(5160,.nested 2 3),(4806,.both 3 4),(17915,.nested 4 5),(8958,.successor 5)],0x10000001987172281000000183f14aa8100000013258db02100000013138a220100000013f427e68100000012d853e9510000000ef690ef210000000e090b34410000000c2ff759a100000008051659b100000009d27b46810000000603dc1a0100000014237d42510000000eb8e376c10000000f0c73d4610000000a0668915100000009d25b11310000000603c255c10000000774dfe001000000040288f8010000000402977c41000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,3,51],⟨[0,1],[]⟩⟩,[(27517,.height 6),(10192,.successor 1),(3719,.nested 2 3),(8619,.gap 2 5),(15823,.both 3 4),(19881,.nested 4 5),(14250,.successor 5)],0x100000011c9393151000000125c981ab10000000de9e96d410000000c6e4654110000000de9f48d610000000c6e51743100000007fb9fece1000000068007f3d1000000104f58121100000009e27a869100000009e28b36c10000000472b73b0100000013d76b4c010000000c8ad13bc10000000c8ae1ebf100000006b9dcfae10000000d5835f6510000000769dbe0710000000769e9c8a100000002f724d2010000000769e99c1100000002f724ae6100000002f72fce81000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,3,3,55],⟨[0,1],[]⟩⟩,[(22451,.height 6),(7817,.vote 2 3),(9878,.vote 3 4),(16984,.vote 4 5),(6215,.successor 1),(13825,.both 3 4),(15220,.nested 4 5),(7610,.successor 5)],0x10000001309c633f100000012b9fcf891000000109615a6710000000eed93e9e10000000b9c4371d100000009f3b10ba100000009f3a8b6d1000000084b1650a10000000eaa9a25710000000b0eb5397100000006a26aec0100000004f9d0310100000012bbcdd7610000000e639e87e1000000085f07cc81000000065d80e4a10000000bee5aa471000000084b082b8100000004f9d03101000000035135760100000003513779a1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,3,59],⟨[0,1],[]⟩⟩,[(27895,.height 6),(3699,.vote 2 3),(6869,.vote 4 5),(6627,.successor 1),(15825,.nested 2 3),(14742,.both 3 4),(16228,.nested 4 5),(8114,.successor 5)],0x10000001555911c6100000015007d41e10000000ee0e23db10000000cb2e2f7c1000000156aea815100000012ca7741110000000c933401d10000000a5d4ee4b100000011af98547100000008d7cb51310000000ebcf2a24100000006a1d11d0100000014a48ae9f10000000ab1c2d5610000001077511da1000000081cfd86c10000000f79a5fe0100000006a1d8fac10000000b0db66ee1000000046be0be01000000046be46781000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,0,1,1,3,3,63],⟨[0,1],[]⟩⟩,[(21332,.height 6),(42363,.vote 2 3),(9636,.vote 3 4),(26668,.vote 4 5)],0x1000000164d92640100000013eb42280100000011c3e1d0010000000feb69aa0100000010b031a4010000000e4de168010000000e4de168010000000beb912c010000000e4de16801000000098940f001000000098940f0010000000726f0b4010000000feb69aa010000000b26c93201000000098940f0010000000726f0b4010000000beb912c010000000726f0b4010000000726f0b40100000004c4a07801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,5,2],⟨[0,1],[]⟩⟩,[(314,.height 3),(4343,.height 6),(7292,.vote 1 2),(22752,.vote 2 3),(21764,.vote 3 4),(19713,.vote 4 5),(22920,.vote 5 6),(293,.both 4 5),(607,.both 5 6)],0x1000000056cb165e100000004e6cb79c1000000045100cbc100000003d888b54100000003b051e4710000000335f54eb10000000342be074100000002c67cf24100000002788cc83100000001fc4f9f410000000239aa263100000001c668cb4100000001ac9e4281000000013241acc1000000016db3c86100000000fc5300a100000000fc43506100000000d854186100000000c6e2dfd100000000ad26ffe100000000773853c10000000040cef961000000003d80a9210000000049c2ef410000000031a64421000000001cd7e9410000000015c09a810000000035f684410000000011ff74210000000011f79c01000000000000000,0xdffecfffe0ffff4c1aded63df75d63bae6373161e9e1f02580007ff9990ea1aa20023fed219081a0c8c100000000047fe023a480000003fff1f0ff0090ccc040000000000000,24⟩,
  ⟨⟨[0,0,1,1,3,5,3],⟨[0,1],[]⟩⟩,[(4465,.height 6),(6517,.vote 1 2),(22426,.vote 2 3),(22259,.vote 3 4),(21322,.vote 4 5),(21933,.vote 5 6),(186,.both 3 4),(346,.both 4 5),(545,.both 5 6)],0x1000000055be3679100000004deccadc1000000044f80392100000003d9ff956100000003bafaa0110000000342d21321000000034b7b630100000002d1732f2100000002716ee2e100000001f69a41e1000000024971d90100000001d453a7210000000193cd74b1000000011b9ffda1000000016bd8c09100000000f961b8a100000000f972642100000000e298a7a10000000071d167a1000000004f9cf6e10000000029bbc8710000000029a93841000000002f84619100000000213303a10000000012f435f1000000000f2257e1000000002235ef41000000000b648881000000000b6cde41000000000000000,0x7bfbfeffefff7ffff7cdefdfffffdcb5f5f3c7baf9f3cef9f17c3a787c1960001dfbfdff7fffdd20769357f700809df7f7fffb40c08361a9a178000e00480086fffff67fe07f4981c000001dfffff67fff80366603ec0001ff800000,38⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,0,1,1,3,5,5,2],⟨[0,1],[]⟩⟩,[(6659,.height 7),(9616,.vote 2 3),(18948,.vote 3 4),(16573,.vote 4 5),(19607,.vote 5 6),(18550,.vote 6 7),(1227,.both 3 4),(2286,.both 4 5),(2748,.nested 5 6),(3786,.both 6 7)],0x100000008d472ca410000000817f062610000000704d6a7d100000006770cd5a100000005452db41100000004b91dd1810000000541ccb0f100000004955053e1000000049fda4cf100000003efd136c1000000036398f6a100000002fef2840100000003ae9a4cc1000000037b808e8100000002cd10c661000000027f2762b1000000027f27004100000001b3f3b4c100000003a760cf210000000303cc6b510000000282d6b46100000001fc02ff7100000001f0924951000000013f98dec10000000279ef9c2100000001fc095eb100000001a0c1ce21000000013f9c3f91000000013f9bdd2100000000b451324100000004406303a100000003de0934e100000002f176da61000000018db06f6100000001c40b8ae100000001ce9583f10000000178b506e100000000ec7cc6c100000000e1feed410000000178c9843100000000bc5c651100000000bc5c02a1000000004b51504100000001c431996100000000e2179a2100000000bc69be41000000004b5c4cc100000000e21cb321000000004b5f00a1000000004b5eb1e1000000000000000,0x200200003b62fbb9fdcdb83b4e023f38951da7013a9c200064000c2418000201ccc00000e01c38400000000000040000000000000000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,0,1,1,3,5,5,3],⟨[0,1],[]⟩⟩,[(6107,.height 7),(3304,.vote 1 2),(11157,.vote 2 3),(19845,.vote 3 4),(15759,.vote 4 5),(17770,.vote 5 6),(16735,.vote 6 7),(1139,.both 3 4),(2121,.both 4 5),(2550,.nested 5 6),(3514,.both 6 7)],0x10000000807ed58510000000769d825a1000000066c9bfb5100000005eb1e870100000004cf459bf1000000044f6189d100000004ce324c910000000430378c81000000043a1540a10000000398c43ba100000003169ece1100000002bb4774e1000000035d13b5b1000000032fc63831000000028ddae6910000000246ade6510000000246c22901000000018c3e0ac1000000035c4e921100000002c6f55251000000024d30b93100000001d22e364100000001c697bc2100000001235f2bd1000000024485f39100000001d225c7a1000000017b5a4251000000012350d33100000001236515e100000000a326c8410000000396ef742100000002bb5c9dc100000001713304b100000001a39c6b8100000001ad7a1fa1000000015dbc7ec100000000db97113100000000d1d31c21000000015da1e62100000000aeccf1b100000000aee134610000000045f07a4100000001a39ab4c100000000d1cafcc100000000aee34d210000000045f227a100000000d1c43de10000000045e6ad810000000045f6e2e1000000000000000,0x4200001b6f6c763380ffcf00807538400030c8200c019000800e7380080200c618a000000000000000000000000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,0,1,1,3,5,5,5],⟨[0,1],[]⟩⟩,[(9203,.height 7),(30235,.vote 1 2),(8813,.vote 3 4),(1956,.vote 4 5),(17246,.vote 5 6),(16773,.vote 6 7),(389,.both 1 2),(1984,.both 3 4),(3697,.both 4 5),(4444,.nested 5 6),(5259,.nested 6 7)],0x100000008f42632510000000808ea3e310000000880a6faa100000007fda5b0d100000006bee020d100000005eeb37e7100000006df1f0af100000005cb322cd100000005be6439d10000000577338f41000000044e5b56b10000000412a08aa1000000054c83ca6100000004ec899a1100000003e7ea88b10000000364ea14a10000000364dcb921000000023d3862810000000507a11ba1000000048dbc78c1000000039f9d727100000002e3256b9100000002c01ddc7100000001b26d4f0100000003202c452100000002e3363d11000000021275c01100000001b27c658100000001b26f0a0100000000e1ad700100000004dc8637410000000476eff0d10000000373d2598100000002b55324d10000000261548741000000016d983aa1000000029e685c41000000026172543100000001964ded510000000130b87ca10000000130ab21210000000079dd828100000003464a802100000002db48c82100000001e7878001000000016da3b2e10000000130aac1010000000079dd35a100000001aaa6e811000000016db1274100000000b6de79f10000000079e947a10000000079de9801000000000000000,0x600674e4300101e67494180140000019540800218000000072dc09800030bda91100200249000000004caa00000002,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,0,1,1,3,5,5,7],⟨[0,1],[]⟩⟩,[(4441,.height 7),(17653,.vote 1 2),(17933,.vote 2 3),(18642,.vote 3 4),(13045,.vote 4 5),(11883,.vote 5 6),(8895,.vote 6 7),(917,.both 3 4),(1708,.both 4 5),(2054,.nested 5 6),(2830,.both 6 7)],0x100000005c049ca810000000548adb36100000004964f29b1000000043baa75a1000000034538ba1100000002e5eb4be10000000363de4c5100000002f24869e100000002ee410f210000000285ec59c100000002113bf84100000001e13a4841000000025cb079d10000000245da109100000001c37b46810000000190f80e5100000001910083f10000000108794c410000000282e89201000000021a8b2c6100000001aad36541000000015564943100000001452a251100000000c88f8f9100000001a1738001000000015544bca10000000101bb97c100000000c87b68f100000000c883de9100000000681594c100000002333e8de10000000151f216e10000000119a0d12100000000a8f98a0100000001198b6e21000000008cc21a71000000008cca901100000000384e22c100000001520602e100000000a907aea1000000008cdd7a4100000000385d448100000000a8ee356100000000384d25a1000000003853ea21000000000000000,0x2c00000018007399d940804332000cc9a5000000000008000000000000000000340196001806000000000000000008000006881a9840003190203193080004000002040000000100000400000000000000002008001000000000000002,9⟩,
  ⟨⟨[0,0,1,1,3,5,5,9],⟨[0,1],[]⟩⟩,[(5357,.height 7),(14713,.vote 1 2),(25898,.vote 2 3),(20330,.vote 3 4),(11813,.vote 4 5),(9172,.vote 5 6),(4963,.vote 6 7),(103,.both 1 2),(1503,.both 4 5),(2405,.nested 5 6),(3743,.both 6 7)],0x10000000711f0d441000000067efff121000000060835f781000000054b9bef610000000492605d6100000003f0cded51000000049ad3a74100000003da4a80c100000002ac9f741100000002600d92d100000002adabfb3100000002593b21c100000002bc5f60910000000286dab19100000002702357e100000001f505c161000000014b0ef69100000001347e95210000000318bce65100000002bc6495b100000002606c716100000001e15e6221000000013e51141100000000fa8ac05100000001a762f6d1000000017935e421000000014b68fdc100000000fa862c71000000009266d631000000006c1884610000000275e5c781000000020a5f99a100000002b46553910000000229e86f410000000133562be10000000114f194a10000000133b889c100000000e6c87671000000005c4d8c61000000017155e8410000000114ffca21000000005c567be1000000008a7db291000000005c52d261000000000000000,0x640034d414ca0000001028100000000001240000000000003201000000100000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,0,1,1,3,5,5,11],⟨[0,1],[]⟩⟩,[(4227,.height 7),(14873,.vote 1 2),(26079,.vote 2 3),(19759,.vote 3 4),(12448,.vote 4 5),(11594,.vote 5 6),(4982,.vote 6 7),(1186,.both 4 5),(1898,.nested 5 6),(2954,.both 6 7)],0x1000000059af09de100000005247f9a8100000004af29a281000000042da3bd410000000394d1b221000000032496e8e10000000390baa201000000030a37d181000000022074f5a100000001dfbc09e100000002214e976100000001da5f71810000000231692f7100000001fe5a1c2100000001d8d8a161000000018b49c00100000001052a156100000000f36108c1000000028fbc0ed10000000228aed92100000001ddeec9e1000000017bd8938100000000fb253fe100000000c5ae81a1000000016c36e5d100000001299a554100000001034aeb2100000000c5a559e10000000073796b21000000005543ea4100000001a4e54ac100000001b528288100000000f6e0e38100000000da93b2c100000000b61ff6610000000048d9344100000000da9c8bc10000000048e14a410000000048d9f741000000000000000,0x3a92000e3a60958c383c1000000034035007340000000000000000349d30041000080000000000074ca1228030a461e010000d48810000000000000,10⟩,
  ⟨⟨[0,0,1,1,3,5,5,13],⟨[0,1],[]⟩⟩,[(4242,.height 7),(14652,.vote 1 2),(25339,.vote 2 3),(19598,.vote 3 4),(13561,.vote 4 5),(11510,.vote 5 6),(4958,.vote 6 7),(81,.both 1 2),(1190,.both 4 5),(1904,.nested 5 6),(2964,.both 6 7)],0x10000000599476d710000000524e7922100000004c6c3ed31000000043176fcc1000000037faf30710000000305fe63e100000003a5729ae1000000030d05fcc1000000021e2fb78100000001e184110100000002128dce8100000001dc1dc441000000022a752c510000000200375a3100000001ee25ed71000000018cc1191100000001062beec100000000f44e6981000000027387ff31000000022a81dcc100000001e1a8aa11000000017d1b273100000000fc0611a100000000c65cfcd1000000014f248831000000012aaad4a100000001065e10d100000000c65cfcd10000000073ecaa41000000005597ec81000000022446f2a100000001b6a64ac100000000db55fec100000000f3a806d100000000b6c549d100000000491e908100000001245bf8e100000000db4a9941000000004918ddc1000000006d9dce81000000004918ddc1000000000000000,0x40019000ea74d10a6c603403a1000000040181a80334000000000000001a8088430000008000000000001d3240c9a6025331c0400000c81901000001200000000000000c800000000000002,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,0,1,1,3,5,5,15],⟨[0,1],[]⟩⟩,[(3416,.height 7),(14246,.vote 1 2),(25038,.vote 2 3),(21839,.vote 3 4),(14186,.vote 4 5),(11169,.vote 5 6),(5229,.vote 6 7),(958,.both 4 5),(1534,.nested 5 6),(2387,.both 6 7)],0x10000000487a608210000000427ee388100000003c91ca58100000003606fb7c100000002d5e536c100000002762d672100000002e1a27ae10000000274ee1c6100000001b80b8ba10000000183ba2af100000001aeaee661000000017f62842100000001c5a06641000000019c5d8c71000000017e10e691000000013f6a42b100000000d311345100000000c4af90a100000002120292c100000001beb79f7100000001825132f100000001330961e100000000cb0986e1000000009fd04ec10000000126481bc100000000f074775100000000d18559b1000000009fb4d781000000005d56db710000000044eb3ae100000001614130e100000000b0a0d38100000000931e2f81000000003ad91ae100000000b0b5e041000000003aee9dc1000000003ad8a4c1000000000000000,0x20000000c0001a94580937002e00000000300080368020c7681200008080048000030000000000006330404018000004100800000000080006603a858507003a008200064aea064007190440008008004000400000000000,10⟩,
  ⟨⟨[0,0,1,1,3,5,5,19],⟨[0,1],[]⟩⟩,[(2609,.height 6),(2700,.height 7),(18069,.vote 1 2),(18889,.vote 2 3),(18402,.vote 3 4),(15040,.vote 4 5),(13702,.vote 5 6),(7986,.vote 6 7),(92,.both 1 2),(1350,.both 3 4),(1159,.nested 5 6)],0x100000006d27c1041000000064318a1c100000005892da761000000050cd5b2c100000004a80683610000000434958931000000043d7c83a100000003c11dc6c1000000049915179100000003bb6fd3d100000003530c37c100000002c852bc8100000002155379d100000001ebedfd91000000016f7a43e1000000014611638100000002519b59310000000187f5cc0100000002bb069ba100000002682ac50100000001c24db3e1000000016f6b150100000001e07a61610000000128bde1a1000000016f6ee9a1000000014606094100000000c99bee6100000000a02c45c10000000128c69431000000009a7ec801000000022f19f791000000019eb417d10000000136507bc100000000f8d6648100000000cf5e65310000000052f83c0100000000cf4781d10000000052e5ec810000000052ece1c1000000000000000,0xc4000658000324080ca400100000200000000000a46000048200000000001aa3004000c82800040000011000000000000044000000000002,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,0,1,1,3,5,5,23],⟨[0,1],[]⟩⟩,[(2429,.height 6),(2514,.height 7),(17555,.vote 1 2),(19826,.vote 2 3),(19007,.vote 3 4),(15236,.vote 4 5),(13404,.vote 5 6),(7608,.vote 6 7),(86,.both 1 2),(1257,.both 3 4),(1080,.nested 5 6)],0x1000000065a0bd96100000005d48dc6e1000000052784487100000004b3b2ffe10000000455c7c87100000003ea4f60f100000003f2a84211000000037ed5f8a10000000447e14b71000000037988c1410000000318524ac100000002972f640100000001f08ee87100000001c9f63151000000015623f0d1000000012f8ab9410000000228a26ac1000000016ce51601000000028b273571000000023dee4be100000001a37bed1100000001564202a100000001bf7803f100000001145ff401000000015629a571000000012f906de100000000bbbdc11100000000952388a1000000011454c641000000008fda2c0100000001820d274100000000e7a0e00100000000c100fcc1000000004d30be0100000000c1134c41000000004d3f6401000000004d3672a1000000000000000,0x88000c980009204064880040001000000000000148c0000902000000000006a8c01000d201188004002000000008000000000000440000000000002,7⟩,
  ⟨⟨[0,0,1,1,3,5,5,27],⟨[0,1],[]⟩⟩,[(2887,.height 6),(1604,.height 7),(15247,.vote 1 2),(24081,.vote 2 3),(22574,.vote 3 4),(15762,.vote 4 5),(11968,.vote 5 6),(4592,.vote 6 7),(1283,.nested 5 6)],0x100000005cecd5681000000054e50458100000004d70072c1000000044d562381000000041f73ec41000000039ef6db4100000003c3abd441000000033a01850100000002cbe0c541000000025490f281000000029dfcb9410000000226ace68100000001b3f672010000000186126601000000016f20600100000001413c540100000001413c5401000000011358480100000002826a02010000000226a3bec100000001cadd7b81000000016f1738410000000131ead1c100000000e56fa821000000011358480100000000e5743c0100000000b79030010000000089ac24010000000089ac2401000000005bc81801000000015cc065410000000113549e81000000005bc81801000000005bc46e81000000000000000,0x120000190040800000004010490900000000000000440000800000000000530000020000200040000020000000000018000000000002,8⟩,
  ⟨⟨[0,0,1,1,3,5,5,31],⟨[0,1],[]⟩⟩,[(2583,.height 6),(1435,.height 7),(14622,.vote 1 2),(24028,.vote 2 3),(22997,.vote 3 4),(15980,.vote 4 5),(12306,.vote 5 6),(4901,.vote 6 7),(1148,.nested 5 6)],0x10000000532343a0100000004bf3f8401000000045480db0100000003d956180100000003b047d701000000033d532101000000035e2b550100000002e3009201000000028077f6010000000215b94d01000000025769b50100000001ecab0c010000000186076981000000015cf928810000000148720801000000011f63c701000000011f63c70100000000f6558601000000023ec78e0100000001ecab0c01000000019a8e8a0100000001487208010000000111b45c0100000000cd47450100000000f655860100000000cd47450100000000a4390401000000007b2ac301000000007b2ac30100000000521c820100000000f655860100000000521c820100000000521c8201000000000000000,0x8000006401018c84010000012006003261200000040000000000083000008000c00000000001184100065048004180018000000200000000000000a00000000000002,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,0,1,1,3,5,5,37],⟨[0,1],[]⟩⟩,[(2623,.height 6),(4732,.height 7),(23019,.vote 1 2),(22714,.vote 2 3),(21643,.vote 3 4),(11385,.vote 4 5),(4038,.vote 5 6),(479,.both 1 2),(264,.successor 2),(2443,.both 3 4),(4552,.both 4 5),(2109,.successor 5)],0x100000008b054953100000008080377c1000000071f5c65910000000645c062a10000000413221d41000000037d07b22100000004d617365100000003fc7c48e1000000045e10157100000003a4f120510000000250d506e1000000024948990100000004b0b733610000000465a78d71000000033986376100000002a369be5100000002a35d2cd100000001773921010000000465c94b9100000003cfab1da100000002a37fc651000000020d62ade100000001f44c4a5100000000e12aa80100000003397e2b3100000002ee6f100100000001f450feb100000001773b8e1100000001773114d1000000009616da0100000003397e2b3100000002ee6f100100000001f450feb100000001773b8e1100000001773114d1000000009616da01000000020d50901100000001c241ffa100000000e12645d1000000009618cae100000000961069e1000000000000000,0x6003a3badf1062a46000000000882000060118c296154100000000000002,7⟩,
  ⟨⟨[0,0,1,1,3,5,5,39],⟨[0,1],[]⟩⟩,[(2447,.height 6),(4415,.height 7),(21694,.vote 1 2),(22523,.vote 2 3),(22449,.vote 3 4),(14288,.vote 4 5),(3688,.vote 5 6),(2280,.both 3 4),(4248,.both 4 5),(1968,.successor 5)],0x1000000084267558100000007909a2801000000067052d0c100000006045e2e0100000003d0a3cb81000000035b467181000000048acdd78100000003d4339a010000000423cf05410000000376d93e010000000239a2dd810000000230163f0100000004a7b88841000000041a53b3810000000317d1302100000002762706010000000276220381000000015e0bd10100000003e36c5981000000038e48e901000000025abaef8100000001ea230f0100000001d2cb100100000000d20a6e010000000356f1028100000002bc3fd7c100000001ceb0d181000000015e1a9c81000000015e166fc1000000008c04ba0100000002bc3fd7c1000000015e1a9c81000000015e166fc1000000008c04ba0100000001a42e5901000000008c109001000000008c0d3901000000000000000,0x600193b26ae307336a980000000008000000140518a58000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,5,45],⟨[0,1],[]⟩⟩,[(2802,.height 6),(4011,.height 7),(22623,.vote 1 2),(21359,.vote 2 3),(23643,.vote 3 4),(16697,.vote 4 5),(4868,.vote 5 6),(179,.both 1 2),(2610,.both 4 5),(1209,.successor 5)],0x100000008435ad891000000078b6b61a1000000071cb4cfd100000006434522410000000513031c51000000044f5421a10000000552cce0a100000004624b33c1000000039dc627810000000321a5969100000002c7ff9781000000028151454100000004479f4d4100000003f767ebc10000000371d797d100000002d17a85e100000002167068010000000190d44e0100000004121f60810000000371c6fc4100000002d17930a1000000023121f9c10000000140a6d29100000000f07cf74100000002d182abd100000002814da52100000002167178310000000190d1489100000000f07f620100000000a054ec0100000002167178310000000190d1489100000000a054ec0100000000f080778100000000a0528141000000000000000,0x24e898010000000000008000001004c400000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,0,1,1,3,5,5,47],⟨[0,1],[]⟩⟩,[(2616,.height 6),(3744,.height 7),(23384,.vote 1 2),(21148,.vote 2 3),(24357,.vote 3 4),(16816,.vote 4 5),(4369,.vote 5 6),(2437,.both 4 5),(1129,.successor 5)],0x100000007b5a2a2d10000000704cc83e1000000067af00d9100000005d8b89ba100000004c87efd210000000417a8de3100000004edf5e4610000000417b2d1610000000368ff341100000002ec56742100000002a17cfc110000000256ad0721000000046687fa2100000003b3f1b5610000000363c96f7100000002a1860f3100000001f2db8501000000017626788100000003b84a4c8100000003371f33a1000000029734a461000000020bc9b961000000012b45842100000000e0743f2100000002df89bdb10000000256afa751000000020192b391000000017628a8a100000000e0727f010000000095a1aa0100000001763af8210000000095b050010000000095b21021000000000000000,0x24e8980000000000001000000004013182000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,5,55],⟨[0,1],[]⟩⟩,[(2499,.height 6),(3430,.height 7),(19729,.vote 1 2),(24334,.vote 2 3),(21896,.vote 3 4),(16709,.vote 4 5),(5837,.vote 5 6),(297,.both 1 2),(2328,.both 3 4),(2009,.both 4 5),(931,.successor 5)],0x100000006f913c2c10000000666959d6100000005960d4441000000050709e82100000003b661a351000000034e1aeb3100000003e9092801000000035a06ace100000004720ef0310000000389ae7f91000000027d8f3cf1000000023c0378a10000000359f0b7a1000000031270fc51000000023bf3191100000001dca18b9100000002837b608100000001657c1d0100000002cb150a41000000028390e72100000001ad0f600100000001658c1de100000001dcb3299100000000d6875ba1000000023bf4ae1100000001f4756341000000011df8b47100000000d67a4aa100000001657e1741000000008efe720100000001657e1741000000008efe7201000000008f000701000000000000000,0x18060801100080000000000000001000000060088880c10200000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,5,63],⟨[0,1],[]⟩⟩,[(2913,.height 6),(2913,.height 7),(21346,.vote 1 2),(20327,.vote 2 3),(25180,.vote 3 4),(20322,.vote 4 5),(6998,.vote 5 6)],0x1000000072983e2010000000682d4fc0100000005dc26160100000005357730010000000535773001000000048ec84a01000000048ec84a0100000003e8196401000000041fa9060100000003416a7e0100000003416a7e01000000029abb98010000000317bec48100000002c4675181000000029abb9801000000022b9c5401000000022b9c540100000001a0b53f01000000029abb9801000000024764250100000001f40cb20100000001a0b53f01000000014d5dcc0100000000fa06590100000001f40cb20100000001a0b53f01000000014d5dcc0100000000fa06590100000000fa06590100000000a6aee60100000000a6aee601000000000000000,0x30c00008800400000000000000000000000000808208010000000000000000000000002,7⟩,
  ⟨⟨[0,0,1,1,3,5,5,69],⟨[0,1],[]⟩⟩,[(33144,.height 7),(568,.vote 4 6),(8286,.successor 2),(13810,.gap 3 6),(13810,.gap 4 6),(11048,.nested 5 6),(19334,.successor 6)],0x1000000187d090c0100000015b5d79e010000001a9903e90100000015ea85f201000000129fa0b2010000000f8969c60100000012509b34010000000ea984e1010000000f8969c6010000000ea984e101000000095cfbee01000000086feb74010000001517cca20100000010fa2e12010000000d88e3b8010000000a6a8cb8010000000a4a0c680100000004a152620100000018b1b76001000000159b80740100000010fa2e12010000000de3f726010000000de3f7260100000007b7894e0100000010fa2e12010000000de3f726010000000a4a0c680100000007b7894e0100000007b7894e01000000031636ec0100000010fa2e12010000000de3f726010000000a4a0c680100000007b7894e0100000007b7894e01000000031636ec010000000a4a0c680100000007b7894e0100000004a1526201000000031636ec01000000031636ec01000000000000000,0x4000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,0,1,1,3,5,5,71],⟨[0,1],[]⟩⟩,[(32856,.height 7),(8421,.successor 2),(13797,.gap 3 6),(1546,.both 4 5),(12137,.gap 4 6),(12184,.nested 5 6),(19059,.successor 6)],0x100000018645fe07100000015ac88d9910000001a7ba7815100000015d901f4c100000012908e7d610000000f8199378100000012385da4e10000000e9bca63a10000000f819e9f410000000e9bd125510000000956ada3410000000865c50361000000150b17848100000010f60ff3510000000d89d2fea10000000a478988610000000a4791a40100000004a034bd010000001af3c34f4100000015965229610000001216d856610000000de0a3f8c10000000de0ac146100000007b5b8c8d10000001216c829710000000de0961b610000000ac49bbf3100000007b5a6795100000007b5ad3b010000000315787e010000000de0a3f8c100000007b5b2072100000007b5b8c8d1000000031581bc4100000007b5a6795100000003157316410000000315787e01000000000000000,0x800,4⟩,
  ⟨⟨[0,0,1,1,3,5,5,77],⟨[0,1],[]⟩⟩,[(30835,.height 7),(7744,.vote 4 6),(1127,.both 1 2),(4336,.successor 2),(16458,.both 4 5),(26333,.nested 5 6),(13167,.successor 6)],0x100000019e6ddcd910000001735f242610000001b81c7d391000000167bd18d010000001886e570b10000001493e6b0c1000000198847de1100000014825197810000000f4ff9c8c10000000ed3e66f410000000cadee37210000000c31dadda100000013befe5c010000000fcbfe65c100000011c57e66810000000dd27e704100000007e6037f8100000005ec838a010000001afc41bce100000015b84f808100000015b84d24c100000011c5555b010000000d29e566a100000009df6be431000000111cd88f610000000d29dfe8610000000d29e1317100000009df67505100000005ec74e40100000003f2f898010000000d29df481100000009df65b88100000003f2f751c100000005ec6fff8100000003f2f3a841000000000000000,0x20000,4⟩,
  ⟨⟨[0,0,1,1,3,5,5,79],⟨[0,1],[]⟩⟩,[(30892,.height 7),(9747,.vote 4 6),(3298,.successor 2),(16489,.both 4 5),(26383,.nested 5 6),(13191,.successor 6)],0x10000001a51833861000000175eb740b10000001b9786e9f100000016d12713b1000000186b115f7100000014bb8edbc1000000199d1c947100000014d6bcbe310000000f750020110000000f16a297a10000000cd1d7bb210000000c737a32b10000001382c957d10000000fd34e272100000011885f02510000000dd8e3d1a100000007e9a5ac8100000005ef3b57010000001ab85a587100000015c2c58c3100000016f0983b8100000011cdebdfa10000000d3041d5b100000009e432a46100000011155b4e910000000d30315af10000000d93a76c7100000009e424e8c100000005ef49fd0100000003f4dbfe0100000009e431923100000003f4e61f2100000003f4db22a1000000000000000,0x800000,4⟩,
  ⟨⟨[0,0,1,1,3,5,5,87],⟨[0,1],[]⟩⟩,[(30821,.height 7),(10965,.vote 4 5),(4561,.vote 4 6),(8232,.vote 5 6),(1622,.successor 2),(16222,.gap 3 6),(12977,.nested 5 6),(14600,.successor 6)],0x100000019be3affc1000000167ad722c10000001bcf7cce6100000018dcc0d4c100000011f28d71c1000000101756c8010000001409436e4100000010cb72dfe100000013c2b23ec1000000137d2b7a610000000c824afcc10000000c53ec42810000001155f62a010000000f449d78010000000a1580420100000008042790010000000c161014010000000570511b01000000196e42e46100000015c57bd42100000010cb4e40e10000000d4fa491410000001050e2d64100000009107356e10000000e80bfde010000000c15fefd010000000740589c010000000570427501000000091081128100000003a02c4e01000000091085a66100000003a02ff78100000003a03af401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,5,5,95],⟨[0,1],[]⟩⟩,[(26767,.height 7),(13988,.vote 4 5),(31337,.vote 5 6),(4966,.both 1 2),(15295,.nested 5 6),(7648,.successor 6)],0x100000018b254db01000000164d0ae8e10000001c056f8da100000016a4edfa210000001842fcde61000000142a07826100000019e26c27210000001481ea93a100000011c66f838100000011181b34010000000fa36c1d010000000ef517cd810000000e68d12d810000000aaf14aa010000000c12f6a361000000088c114381000000088c11438100000006690ddd0100000018fd6fabe10000001362f1002100000015503061110000000fced699c10000000e3ea36dc10000000aaefa1d210000000c12e0aa61000000088bfef40100000009bd09c9c10000000668ff37010000000668ff37010000000445ff7a010000000445fbd081000000000000000,0x408200000000,4⟩,
  ⟨⟨[0,0,1,1,3,5,5,101],⟨[0,1],[]⟩⟩,[(29415,.height 7),(432,.successor 1),(10551,.successor 2),(13466,.gap 3 6),(11754,.both 4 5),(1280,.gap 4 6),(17153,.nested 5 6),(15949,.successor 6)],0x1000000161df7db8100000014275763a100000016a955883100000012a5fb1d210000001124d06b710000000e2247f7910000000fa37424f10000000ca0f1c7310000000e224927510000000ca0f2f6f1000000081d396f51000000069bef6b3100000014911e4d81000000108dc51f510000000d0ae2dee10000000a085ca9610000000a085e71010000000483bd24010000001751a84681000000143352a5710000000fe720e9e10000000cc8cb94c10000000cc8cd5c6100000006df89edc1000000108deaa2210000000d8b6196610000000a086ebd810000000786522a51000000078653a601000000030287dc010000000a086ebd810000000786522a510000000483cb3221000000030286ac41000000030287dc01000000000000000,0x400,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,0,1,1,3,5,5,103],⟨[0,1],[]⟩⟩,[(29507,.height 7),(10582,.successor 2),(13666,.gap 3 6),(12390,.both 4 5),(366,.gap 4 6),(17649,.nested 5 6),(15840,.successor 6)],0x10000001675d646c100000014727158a100000016c129761100000012eb4d762100000011305e6a510000000e56747e310000000fa93a87d10000000ccf588e110000000e566ac0710000000ccf4ed051000000083a69027100000006b35cf71100000014a2cca18100000010ccf002310000000d324a43610000000a2ead88a10000000a2e9eec010000000494fda50100000019177e50a10000001476b79411000000108212b3210000000cf129e5c10000000cf11b492100000006f28cd04100000011b7ad18410000000dbf078ba10000000a7cf846d100000007a30e5ab100000007a3022d81000000030e08320100000007a2fc0b31000000030e0349c1000000030df98c01000000000000000,0x200,4⟩,
  ⟨⟨[0,0,1,1,3,5,5,109],⟨[0,1],[]⟩⟩,[(27248,.height 7),(1304,.vote 4 5),(17585,.vote 5 6),(631,.successor 1),(7718,.successor 2),(17167,.both 4 5),(18899,.nested 5 6),(9449,.successor 6)],0x100000017da049e2100000015e169b851000000177f6b1111000000131d78dd1100000017dea37aa100000013e4319cd1000000158232f591000000112040c1910000000dec8c97f10000000bef4b99910000000bef547c7100000009f2153be100000013e415c9b10000000fe9ab3ee1000000113d2550510000000d42b7c79100000007f4dcc48100000005f7a4a901000000180a070e810000001329e35d0100000013e75e3ad10000000f90aacf410000000a1d017b9100000007b15ba1e1000000113d38d8510000000d42c8de910000000d42c6bd4100000009f214687100000005f7b34f0100000003fa778a0100000005f79baf3100000003fa659661000000000000000,0x400000,4⟩,
  ⟨⟨[0,0,1,1,3,5,5,111],⟨[0,1],[]⟩⟩,[(27353,.height 7),(2046,.vote 4 5),(18373,.vote 5 6),(7572,.successor 2),(16843,.both 4 5),(18542,.nested 5 6),(9271,.successor 6)],0x1000000184d1b2e61000000163a95e75100000017b5e12091000000138a6665f100000017f90ca061000000143541615100000015b08c9a91000000118511dff10000000e255309710000000c2001e2e10000000c1ffe83710000000a1aad5ce100000013ee6034f1000000102a94f5e100000011736067b10000000d78c750d10000000815521801000000060ffd9201000000183a758e9100000013887e7b61000000145e7bd9510000000fe75e2f810000000a32f1fc9100000007c14a48e100000011736067b10000000d78c750d10000000dde5ed4610000000a1a939551000000060ffd9201000000040aa90c01000000040a99d1e1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,5,5,119],⟨[0,1],[]⟩⟩,[(27642,.height 7),(16834,.vote 4 5),(17065,.vote 5 6),(6009,.successor 2),(16826,.gap 3 6),(4807,.nested 5 6),(10816,.successor 6)],0x1000000180abd6741000000159fd09441000000169070ebc100000013be6b464100000010ec4fa7c10000000f0af297210000000f0aee03410000000d2991dd0100000012cdbff2410000000ffbb3e4210000000b483960410000000966d9908100000010ec6b1f010000000f0b097a810000000966e48d01000000078582e8810000000c893cf10100000005a421440100000016d56d718100000013576c16410000000ea3eed3410000000c05cc90a10000000e1a6ea14100000006fc02b6810000000f0b2a70010000000c894e0801000000078595380100000005a42fea010000000966fa860100000003c2ca9c0100000003c2ca9c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,5,5,127],⟨[0,1],[]⟩⟩,[(22656,.height 7),(17337,.vote 4 5),(20188,.vote 4 6),(39819,.vote 5 6)],0x100000018b9c17b0100000016318ffb0100000016c9bd800100000014418c000100000016c9bd800100000013a95e7b0100000014418c000100000011b95a800100000011b95a80010000000f312900010000000f312900010000000ca8f7800100000011b95a80010000000f312900010000000f312900010000000ca8f780010000000a20c60001000000079894800100000011b95a80010000000f312900010000000f312900010000000ca8f780010000000a20c6000100000007989480010000000ca8f780010000000a20c600010000000a20c60001000000079894800100000007989480010000000510630001000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,0,1,1,3,5,7,2],⟨[0,1],[]⟩⟩,[(6848,.height 7),(15482,.vote 2 3),(19417,.vote 3 4),(16611,.vote 4 5),(13637,.vote 5 6),(15331,.vote 6 7),(1534,.both 3 4),(2858,.both 4 5),(4000,.both 5 6),(4282,.nested 6 7)],0x100000009405c2ee1000000086a45804100000006a1e199a1000000068c3f8f81000000053d03dda100000004ccd7e3a100000004f6bdc4a100000004808f3e8100000004b1242e7100000003d8f36fc1000000034d0c3fa100000002d3193a4100000003d8de32e1000000038276c07100000002a1b67801000000025aa01201000000025a9eeab10000000183de6f0100000003628eac510000000218cb84e100000001f6dda981000000012d452d510000000218e5cb71000000012d52e441000000012d51bcf10000000092d3e4010000000585fae4e100000004f94e284100000003ae1c1b8100000002381e61a100000002353fae810000000265d49e7100000001d70dd1c1000000014b26a1a1000000011a9d8e4100000001d7213f3100000000eb8e580100000000eb8d30b1000000005e36a7010000000235417f81000000011a9bb98100000000eb853041000000005e304041000000011ab0bec1000000005e3b3901000000005e3a4cc1000000000000000,0x10e00ccb08b80f0006500100108011002000000000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,7,3],⟨[0,1],[]⟩⟩,[(5565,.height 7),(23841,.vote 2 3),(20877,.vote 3 4),(17307,.vote 4 5),(11218,.vote 5 6),(9981,.vote 6 7),(1357,.both 3 4),(2528,.both 4 5),(3538,.both 5 6),(3788,.nested 6 7)],0x100000007419dd94100000006c88488610000000542e3b331000000053dda0e21000000041551851100000003c030a7a100000003e53d18d1000000038acb556100000003b5ca41610000000304a397110000000288e12281000000022b1791c10000000309bc926100000002cd3a9a0100000001ff63e94100000001ce991e7100000001ce9ca271000000011ebbf34100000002db38b31100000001b78ae101000000019282c29100000000e73b451100000001b7a7e6b100000000e74805e100000000e74b89e10000000065ae460100000004666ee461000000034172b02100000001f6a06ca100000001f4123d61000000021f11296100000001a0c1a2110000000124ff2d8100000000fa0cbfc100000001a0c5504100000000d0656f7100000000d068f37100000000535f674100000001f3f5132100000000f9f407a100000000d0531ff100000000534df14100000000fa0b3f61000000005358252100000000535af521000000000000000,0x33362a864a13c07c5803200940c8900000007000808000001364088000481d89a261821d88d531c038c9000000000000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,0,1,1,3,5,7,5],⟨[0,1],[]⟩⟩,[(4172,.height 7),(16569,.vote 1 2),(19118,.vote 2 3),(19971,.vote 3 4),(13517,.vote 4 5),(9983,.vote 5 6),(9459,.vote 6 7),(873,.both 3 4),(1626,.both 4 5),(2276,.both 5 6),(2436,.nested 6 7)],0x10000000575c7a861000000050582442100000004627e84f100000004089a7ca1000000031598379100000002bc76e801000000033cd7499100000002cede33e100000002c7b6ca710000000267a5007100000001f52f232100000001cac1edc1000000028c41c211000000022a8fe44100000001d178f701000000017e4d2fb1000000017e5623e100000000fc3e80810000000200ce621100000001452cb2f10000000135d8771100000000bf2c5ff10000000145313d7100000000bf2a2b1100000000bf331f41000000006355b0010000000240273cf10000000217ee0ca1000000017dd5b19100000001418773e1000000010bf9187100000000a0c0ddc100000001342ed5a1000000010bfe0a1100000000a777e7010000000085f6f7b10000000085ffebe100000000359320810000000141a18aa100000000a0ce1261000000008609473100000000359a9cc100000000a0d1b461000000003598d8e10000000035a002a1000000000000000,0x37773bc3ad30802d4420001cb4840060891080008000000290000c000000000000000000005b3601882400caa09000000000000000000000115bb3bc390e3804a001b294882192900001000003000040000000200000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,0,1,1,3,5,7,7],⟨[0,1],[]⟩⟩,[(4845,.height 7),(2445,.vote 1 2),(13292,.vote 2 3),(20804,.vote 3 4),(20510,.vote 4 5),(16496,.vote 5 6),(16843,.vote 6 7),(577,.both 3 4),(1074,.both 4 5),(1504,.both 5 6),(1610,.nested 6 7)],0x100000006a44ff061000000061e617fa10000000548db4ff100000004ffc70521000000045f33d89100000003e890dd0100000004265ac51100000003b8f99e61000000038ce5fb710000000323631fc100000002ed67c42100000002959d994100000002fadf8841000000028d7eeb61000000025b70dbb100000001ffc8efa100000001fff78fe10000000195a36b0100000001e8358c11000000016a36bf8100000001589c55710000000100009c81000000016a23f9e100000000ffdf5fc100000000fffe754100000000b91bb20100000001623c8b2100000000d48ad66100000000b12ade11000000006a4a834100000000b1095bf10000000058815551000000005894c2c100000000236c070100000000d48c6f21000000006a46c16100000000589ccc910000000023727541000000006a350f61000000002361d6e100000000237161a1000000000000000,0x43f8816dea770e6477c05241018006a694000b3252d400966ca16a1002012623234a00262246920000001c005000000000070014000000001000000000002002000000000000000000020030000000000000000000000000,11⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,0,1,1,3,5,7,9],⟨[0,1],[]⟩⟩,[(4140,.height 7),(4984,.vote 1 2),(26803,.vote 2 3),(21050,.vote 3 4),(18199,.vote 4 5),(11759,.vote 5 6),(7910,.vote 6 7),(942,.both 4 5),(1756,.both 5 6),(2458,.both 6 7)],0x10000000578f609a100000005047ee10100000004746723c10000000413a4224100000003b4692461000000033ac6c4a1000000037c29c7810000000305b783810000000250b1a2e10000000203bbb8e1000000023f9597a100000001ed747681000000024e82834100000001fa31ca8100000001f4a24ea1000000019b265ec1000000012fac24e1000000010f0e744100000001f0ee20e1000000015e5e52e1000000010e3a2be100000000cda23321000000012631d40100000000cd8eae410000000095893921000000006a951a41000000019f7fa121000000015b27ce81000000019c8ad161000000015b631a8100000000ca8bbbc100000000adb527c100000000b4e2ffe10000000090b19d210000000039e43fc100000000adb65b410000000039eca8410000000039dd0ac1000000000000000,0x382610406929829803269892b39cd80080020000002710400d490082401000800001019c410000666480615400c2501080040000081000080400200000004000000000000000000000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,0,1,1,3,5,7,11],⟨[0,1],[]⟩⟩,[(3603,.height 7),(5954,.vote 1 2),(25687,.vote 2 3),(21925,.vote 3 4),(18121,.vote 4 5),(12524,.vote 5 6),(8488,.vote 6 7),(676,.both 4 5),(1259,.both 5 6),(1763,.both 6 7)],0x100000004d87e00e10000000472d4c12100000003f1f0218100000003a1d29ca1000000035619321100000002f42505c1000000031ba2792100000002bbf77701000000023a1ed5c100000001f0cd5951000000021bb8ba6100000001ceb22a8100000002146e585100000001c5cdf2f100000001cc82d1b10000000181977fc10000000134785e31000000010af30881000000019aafff010000000128863ea10000000104368fd100000000c0bf51110000000109722db100000000c0c7cdb100000000a1a2c3710000000070b346e100000000f8fe46d100000000f92a5b810000000091454251000000007c9855e10000000067d74e9100000000298c7ac1000000007c84eb4100000000297f60610000000029862a81000000000000000,0x2430a43448d8828e8ed60ed380326c604d0203800180000008490c01a02340332018cab1983a00a008044000134590c01a02340000cc807196b4cdc1c65ab65c1d00010220000ec0140010310018c00400400801000000000000000000000060000000000000000000000000000,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,0,1,1,3,5,7,13],⟨[0,1],[]⟩⟩,[(2883,.height 7),(13622,.vote 1 2),(24314,.vote 2 3),(20773,.vote 3 4),(15037,.vote 4 5),(12563,.vote 5 6),(8343,.vote 6 7),(451,.both 4 5),(839,.both 5 6),(1175,.both 6 7)],0x100000003ede67b71000000039c5d8be1000000033d9e486100000002f580870100000002bb9a1e21000000026a112e91000000029339f2210000000240be392100000001ea2fc6f100000001ab8deb7100000001c33429b100000001870ad7e100000001b5a8a4b1000000017375b3810000000180d30501000000013c278a2100000001127fa27100000000e90b7b81000000013b0594c100000000e809fef100000000da230c51000000009ded93e100000000da53e1e1000000009e14a521000000009511d5b10000000066ac9b6100000000c53136f100000000a60bcba100000000530505c1000000005695093100000000453fdc01000000001bb244c10000000052f4fd61000000001ba07c41000000001bb404e1000000000000000,0x6800848d8cc6e382f1d1eed3e0da7006a769c04ccb80303800000000077800d123660bc68ed382cc807b419b599c0413df802f00300f1372d60c0098018000e0180c0c008000000001707021661e34829da70a204084800016187088100c10200000000000002f006998dce63730f1d9ca6cd4ecdad24762506043300000df051a663665e3672529a64664037032c984277c25e20100e4da83000100878534c000000000000000,14⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,0,1,1,3,5,7,15],⟨[0,1],[]⟩⟩,[(2741,.height 7),(7755,.vote 1 2),(25331,.vote 2 3),(19237,.vote 3 4),(17477,.vote 4 5),(15878,.vote 5 6),(10280,.vote 6 7),(169,.both 4 5),(429,.both 5 6),(703,.both 6 7)],0x100000003d9375f51000000038b26aaa1000000033397668100000002ed99580100000002d112b96100000002830204b100000002943c30c10000000248c566210000000219d9ab5100000001d3e716f100000001e574b21100000001a0fc8fe100000001a20919d1000000015dca14e100000001657e76e10000000122b9e421000000013974afb1000000010395444100000001073a19e100000000c082cce100000000dbe1cf91000000009a5b47e100000000ca5a92c1000000008c557da100000000b066b8310000000077926861000000006a7bc4a1000000003a4556c10000000026867da10000000014707381000000002d2a6a210000000011646fc1000000000a618aa1000000000000000,0x1dff0f09b1bcfb17efd5fbc3f1ec8a9c9db4f4eda78d31da8f24eda7876d3cd31bb69e0769c3b4e033a9a6434c25960340780ba0e01c180000000f9fbfe8629b173d5ef0fc76421da70bb9c9a607f7e0dfbbee4d81fcff7fe8c53e19c3e34369c1ecc807fbf837f6fb0d81fcff7fe9cf00007c01c019f9fdff445356787e340eed3c1dda7807b39203fdf05fb7d93607f7c0fd3281fe7fbff4f0fc00c03fdc007c001fe7fdffa70f8000300ff78101fef0110fdc000fdc00012fc70fefc50eed1f006030000005c1800003002000000000000bf8703c3fe95800f769e101a03800000037f1e1f8090400fdff0087b80000400000000000000000,23⟩,
  ⟨⟨[0,0,1,1,3,5,7,19],⟨[0,1],[]⟩⟩,[(3904,.height 7),(5558,.vote 1 2),(24542,.vote 2 3),(20274,.vote 3 4),(20530,.vote 4 5),(13683,.vote 5 6),(7606,.vote 6 7),(1011,.both 3 4),(1011,.both 5 6),(1883,.both 6 7)],0x10000000532c998c100000004c75859a1000000041bb685e100000003df73d7e10000000392cc9491000000033f1807f10000000333d2042100000002e722fa8100000003907161a100000002e6e3dda100000002985d6f21000000022cec300100000001b3b297b100000001741ab12100000001259210a100000000f7f0107100000001d01dd0b1000000013530fa8100000001d1541aa100000001171488010000000173a5fc7100000000e814657100000000f7f8d891000000007bd358d100000000e8146571000000007b8fd7e100000001a232022100000001366c6a1100000000e7e5fb9100000000ba3ca861000000009b363501000000003e114ac1000000009b412f31000000003e1a12e1000000003e1a12e1000000000000000,0x8188800100c80000c60084c00000001100e00222104900600002208000012400499210821920000040000000000000000000100000000000000000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,0,1,1,3,5,7,23],⟨[0,1],[]⟩⟩,[(3316,.height 7),(6544,.vote 1 2),(25325,.vote 2 3),(20732,.vote 3 4),(18961,.vote 4 5),(14291,.vote 5 6),(8431,.vote 6 7),(621,.both 3 4),(621,.both 5 6),(1157,.both 6 7)],0x10000000486d95b41000000042a96da6100000003a6e6222100000003679f6c210000000333ab735100000002e7defbe100000002e3eeb3e1000000029a91158100000002f6b49fd1000000028026ba61000000024b0cd6c100000001f3a8080100000001c3702a5100000001821c87d10000000151e07b61000000011b95819100000001996510e10000000126f5358100000001a1176d6100000000fa2ef401000000012c0f753100000000ccb23e61000000011b94ed71000000009ad1bd3100000000ccb23e61000000008067ac2100000000bebbdff100000000727103a1000000005f5deff1000000002625dd41000000005f5d36d100000000262549210000000026254921000000000000000,0x819000900c800018e0011300000000220064800c99210100000000020044100000490109325101424c94004008000000000000000000000001000000000000000000000004000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,3,5,7,27],⟨[0,1],[]⟩⟩,[(3308,.height 7),(6536,.vote 1 2),(23586,.vote 2 3),(22259,.vote 3 4),(19315,.vote 4 5),(14844,.vote 5 6),(8473,.vote 6 7),(586,.both 5 6),(1093,.both 6 7)],0x1000000049fb5f6a100000004411172a100000003d910d3310000000383c86aa1000000036e443921000000030f9fb521000000031950def100000002bcf8c0010000000283eb73c1000000022a0a4111000000025256ad2100000001f629156100000001f7cb455100000001ab9e598100000001ad93414100000001633a967100000001633a9671000000012ac0a0a100000001bd244af1000000011a6718b1000000011a6718b100000000cb54e4a1000000013f281e1100000000c069d41100000000c069d41100000000835714210000000086a5e6b1000000006c23d90100000000241278610000000023fee841000000000000000,0x1200000611020999212600000001802480849928028000000028140000920212c9400b0949600300280000000c0000100100000100000000000000000000000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,3,5,7,31],⟨[0,1],[]⟩⟩,[(2941,.height 7),(7018,.vote 1 2),(23465,.vote 2 3),(22051,.vote 3 4),(18811,.vote 4 5),(15140,.vote 5 6),(9800,.vote 6 7),(270,.both 5 6),(503,.both 6 7)],0x10000000430616be100000003dc3ce4e10000000383c954110000000333f3d6e10000000327edab0100000002d3c9240100000002da5d9351000000028747d401000000026d056941000000021b125cb1000000022b80160100000001da9bd1210000000203ee0f7100000001b84c21d100000001b93135c1000000016e6659d1000000016e6659d1000000012bd23ee10000000197dd395100000000fbc68e9100000000fbc68e9100000000aeca00e1000000015dd101b100000000d2501db100000000d2501db1000000008d9e73610000000031c077010000000010955821000000001095c6c1000000000000000,0x1820900000c22040f17b5283c7b1000000f08c03a480f84f64be26c786f80080780202f080000e9203f14fa4bf0ec7c37e29f497f001fc205f00201e0001f8000c0fc301fc3c31806008000000000000000000000000000000000000000000000000000000,18⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,0,1,1,3,5,7,37],⟨[0,1],[]⟩⟩,[(2226,.height 6),(4015,.height 7),(28333,.vote 2 3),(26577,.vote 3 4),(24867,.vote 4 5),(6256,.vote 5 6),(2073,.both 3 4),(3863,.both 4 5),(1789,.successor 5)],0x100000007a16cda1100000006ffb5e36100000006060560710000000578ea04c1000000037861f9b1000000030d9e28b10000000421935e71000000037b80f4c100000003c3d82fb100000003269173e10000000206286ab100000001fd6e0561000000043bf3a24100000003bb4abaf100000002d0439c21000000023d33e701000000023d1f74f1000000013e6e8e01000000033bbc9ec100000001bdb2fac100000001a8732fe100000000beff7761000000027cdc54c1000000013e73f981000000013e62efc1000000007f5f6c0100000003099081f1000000027cdc54c100000001a4de8281000000013e73f981000000013e62efc1000000007f5f6c01000000017e1da4a1000000007f63c201000000007f5620a1000000000000000,0xf7c80e638f8f76e1f1eedc00000200001b3cc1e3800000000000000000,9⟩,
  ⟨⟨[0,0,1,1,3,5,7,39],⟨[0,1],[]⟩⟩,[(2195,.height 6),(3960,.height 7),(28479,.vote 2 3),(26755,.vote 3 4),(24994,.vote 4 5),(5997,.vote 5 6),(2045,.both 3 4),(3810,.both 4 5),(1765,.successor 5)],0x100000007868d1b6100000006e711592100000005f0cfa7b10000000565a699a1000000036c0e57d10000000302c7ba010000000413002f51000000036f3748e100000003b6a21041000000031b7d0cd100000001fefacda100000001f665cb41000000047de2fe9100000003ae13b5d100000002d9021c610000000235397791000000023538b2b10000000139ff4d01000000033074a8a100000001b79ea9e100000001a2b116d100000000bc667e41000000027410c651000000013a059271000000013a04ee61000000007d995201000000027410c651000000013a059271000000013a04ee61000000007d9952010000000178da7fe1000000007d9e5661000000007d9dd321000000000000000,0x7df901ccb8f8f35c17c79ae00200000400081b9f183e3800000000000000000,10⟩,
  ⟨⟨[0,0,1,1,3,5,7,45],⟨[0,1],[]⟩⟩,[(2268,.height 6),(3247,.height 7),(26215,.vote 2 3),(31869,.vote 3 4),(26668,.vote 4 5),(6641,.vote 5 6),(2113,.both 4 5),(979,.successor 5)],0x100000006efa5a0f100000006564e0dc100000005c2c16e810000000511d8f0210000000425cce1a1000000038c754e710000000446477ee1000000038c7c04e100000002f50910d10000000288e6e00100000002480030d100000002071f19a100000003ecca7e310000000335f794e100000002f078fac1000000024804aa7100000001b0963001000000014470a40100000002c9dafc2100000001c644b8e1000000010392e80100000000c2ae75a1000000020725d0110000000144763c0100000000c2a9fc010000000081c6a80100000001bd5c25310000000144763c010000000081c6a8010000000081cb21a1000000000000000,0x6f90118f1cd705e3b5c0020000000007021f1c1f1ee00000000000000000000000,10⟩,
  ⟨⟨[0,0,1,1,3,5,7,47],⟨[0,1],[]⟩⟩,[(2246,.height 6),(3215,.height 7),(26319,.vote 2 3),(31940,.vote 3 4),(26668,.vote 4 5),(6551,.vote 5 6),(2092,.both 4 5),(969,.successor 5)],0x100000006de395641000000064661f70100000005b444d40100000005051a7981000000041b70e0810000000383998141000000043b8b0081000000038394468100000002edad33c1000000028291986100000002425203c100000002020e138100000003ecae0941000000032de6ae8100000002fa46ff8100000002424e874100000001ac63f80100000001414afa0100000002c2c6b78100000001c1c4e8810000000101046c6100000000c0c31981000000020208d8c10000000141469e6100000000c0c6960100000000808464010000000141469e610000000080846401000000008080e781000000000000000,0x37c8098f1cd705e3b5c0020000000001f0347c707e3ed00000000000000000000000,11⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,0,1,1,3,5,7,55],⟨[0,1],[]⟩⟩,[(2150,.height 6),(4006,.height 7),(25785,.vote 2 3),(26119,.vote 3 4),(34762,.vote 4 5),(5175,.vote 5 6),(2003,.both 3 4)],0x1000000070b5a6d810000000663a71661000000055cbcdc5100000004f28e34a1000000047f639241000000041709259100000003f410877100000003817552e100000004ea25b15100000003cddf7c51000000033b85b401000000028b65d0010000000373fe454100000002d9c7a2c1000000025380714100000001e0e53cb100000002c8edba5100000001b84fba0100000002c8f292a100000001d2dfd4e1000000025ccd10510000000157d6760100000001e3b8eea100000000eda630e100000001b853c39100000000e539a4010000000133936391000000007b062401000000007b095ee1000000000000000,0x39e06b1c6b0171ac000000000000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,7,63],⟨[0,1],[]⟩⟩,[(420,.height 6),(3552,.height 7),(2157,.vote 1 2),(30776,.vote 2 3),(33332,.vote 3 4),(28171,.vote 4 5),(1592,.vote 5 6)],0x100000004886e50010000000416ca840100000003a526b801000000033382ec01000000033382ec0100000002c1df200100000002c1df200100000002503b540100000002c1df200100000001de97880100000001de978801000000016cf3bc0100000002c1df200100000002503b540100000001de978801000000016cf3bc01000000016cf3bc0100000000fb4ff00100000002c75d600100000001fc1e200100000001967e80010000000130dee00100000001fc1e20010000000130dee0010000000130dee00100000000cb3f40010000000018085801000000000000000,0x9002500b14e0000020030870001c0220081880e13088e10000000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,3,5,7,71],⟨[0,1],[]⟩⟩,[(21927,.height 7),(9685,.vote 4 5),(10347,.vote 5 6),(4759,.successor 1),(5973,.successor 2),(9517,.gap 3 6),(8866,.both 4 5),(16517,.both 5 6),(12410,.successor 6)],0x10000000f22a88a510000000df502bef10000000fd94e2d510000000e7a4406f10000000d8bb6218100000009f7f1fb210000000b05651b610000000a17d0cb610000000b08385be10000000a07df2c8100000006c715ffe1000000061c2fe0a10000000ad05a7f010000000a5ec67f61000000068f297d010000000606f7a5b100000007173941d10000000330d9c3210000000ff43fcb010000000aa2d50501000000099285a1110000000551648cb100000009929b9ce1000000055176de9100000005516af3010000000220912e010000000aa2d505010000000661b2d6010000000551648cb100000002208c0f61000000055176de9100000002209ab7410000000220912e01000000000000000,0x601100000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,7,79],⟨[0,1],[]⟩⟩,[(20813,.height 7),(2934,.vote 3 4),(18833,.vote 4 5),(15902,.vote 5 6),(1472,.successor 2),(10747,.both 4 5),(20023,.both 5 6),(9276,.successor 6)],0x1000000125d92e6f1000000104ad29ee10000001380971ad10000001260a0d7d1000000106be396a10000000e04e8ce91000000113aad4a81000000101ab707810000000a26a38d0100000009fc81115100000008dc8d82b100000008b26b07010000000ab35311d10000000b019c7a810000000898876c2100000008988bc7c100000005285ab0b100000003de44a66100000010a90074910000000ce4d7287100000008988f26e100000006726c741100000008ec713cd100000006725fcf5100000003de3a8901000000029427060100000007bc851a6100000002942fbd410000000294259fe1000000000000000,0x12001000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,7,87],⟨[0,1],[]⟩⟩,[(18057,.height 7),(4571,.vote 3 4),(15259,.vote 4 5),(17930,.vote 5 6),(8709,.both 1 2),(8709,.successor 2),(9349,.gap 3 6),(8709,.both 5 6),(8709,.successor 6)],0x10000000c9bbfbc910000000c9bc7e0a10000000d09a9c7010000000bebe5d8e10000000b9055e5b1000000086dec688100000008b72dacc1000000079969bea10000000a84e0a681000000090f2ef5710000000657052e61000000055de1e26100000009671c4fd1000000085ba8b2c1000000053940d7b1000000042dcd3aa100000006f71530d100000003225a06210000000e4182eb61000000085bbf1451000000096737913100000005395256210000000750323a0100000003225864010000000539504b810000000216e59801000000053964a5a10000000216f5e0210000000216f43e01000000000000000,0x24400000000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,7,95],⟨[0,1],[]⟩⟩,[(17522,.height 7),(10037,.vote 3 4),(20702,.vote 4 5),(29501,.vote 5 6),(204,.successor 0),(5563,.both 1 2),(11331,.both 5 6),(5139,.successor 6)],0x1000000106d9c1b710000000f11a61561000000154032cb6100000012c55f76710000000f113005510000000c59a03d8100000011b233c8410000000efa3543610000000af50f9fd10000000ae95b41d10000000995ee1da1000000098a39bfa10000000976c215410000000831562cf100000006d55bb88100000005795fbe1100000005795fbe11000000041a3e3be10000000f5fec39210000000af2e41b3100000009270ee45100000006dbb9da9100000006eb6701010000000426d767010000000426d7670100000002c48f9a0100000002b80514e1000000000000000,0x922102000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,0,1,1,3,5,7,103],⟨[0,1],[]⟩⟩,[(20776,.height 7),(10661,.vote 4 5),(23490,.vote 5 6),(4880,.successor 2),(2750,.both 3 4),(5997,.gap 3 6),(10710,.both 4 5),(13789,.both 5 6),(6946,.successor 6)],0x10000001030df6d910000000e8c2bfa310000000d8c35f5e10000000d8c2877310000000c537e1c610000000a8c06d1a1000000098c087c41000000098c0213a10000000a8c041be1000000090bfb8fd1000000068be08b21000000058bd957210000000b655f1c010000000b8c1c3ee100000007652ce5410000000765241e110000000765200d71000000038bc60321000000110050e5410000000be8ea684100000009f0b016d100000005ba4178e10000000aa345fee1000000065d4d9fa1000000065d4a3c7100000003175be40100000005003222110000000200156881000000020012b2c1000000000000000,0x4020400000000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,7,111],⟨[0,1],[]⟩⟩,[(18701,.height 7),(8887,.vote 3 4),(13943,.vote 4 5),(21685,.vote 5 6),(4740,.successor 2),(11305,.both 4 5),(14172,.both 5 6),(6565,.successor 6)],0x1000000128df3c1c100000011164c29110000000ff8dda5610000000fbafe0c510000001016f813a10000000d9016e2f10000000d08688b610000000c34ce9f61000000097e711d8100000008233322e100000008233d385100000006c800a7210000000cb9bcdbf10000000c4e84666100000009de5757a1000000090aba31b1000000056cd451e100000004119ee9810000000faab2f3110000000b9ce41ae100000006bfdacd210000000520d74c210000000a0902a4f100000006c81015410000000411a4280100000002b66d700100000002b66c3aa1000000000000000,0x480400100000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,7,119],⟨[0,1],[]⟩⟩,[(22301,.height 7),(5106,.vote 3 4),(23068,.vote 4 5),(38374,.vote 5 6),(11150,.gap 3 6)],0x100000012b1602701000000103356c001000000103356c0010000000ef44e63010000000c764c4f010000000b3743f2010000000b3743f20100000009f83b95010000000db53eb3010000000bd6b5d10100000008b9333801000000077a2adb010000000d15be2e010000000bd6b5d1010000000819ab600100000006daa3030100000009f8232b0100000004fc1a210100000012ecdb34010000000c762f03010000000ce07aed01000000077a1c35010000000e04a5d901000000077a1c350100000009589a1a8100000004fc12ce01000000027e021401000000000000000,0x100010000000000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,5,7,127],⟨[0,1],[]⟩⟩,[(17834,.height 7),(35695,.vote 4 5),(46471,.vote 5 6)],0x100000013ee592c0100000011f01d0e0100000011f01d0e010000000ff1e0f00100000011f01d0e010000000ff1e0f0010000000ff1e0f0010000000df3a4d2010000000df3a4d2010000000bf568b4010000000bf568b40100000009f72c96010000000bf568b40100000009f72c960100000009f72c960100000007f8f0780100000007f8f0780100000005fab45a010000000bf568b40100000009f72c960100000007f8f0780100000005fab45a0100000007f8f0780100000005fab45a0100000005fab45a0100000003fc783c01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,0,1,1,3,5,9,2],⟨[0,1],[]⟩⟩,[(2152,.height 4),(2152,.height 5),(4076,.height 7),(5394,.vote 1 2),(32612,.vote 2 3),(18478,.vote 3 4),(13853,.vote 4 5),(6918,.vote 5 6),(12212,.vote 6 7),(76,.successor 3),(2076,.both 6 7)],0x1000000099abd044100000008a8cb218100000007a10df68100000006bc34cc010000000675f0840100000005885c340100000005bd32c68100000004cf9e76810000000416d3d8c1000000035e1a6601000000039bbd490100000002e2ff8b8100000003c367d2e1000000035e13f5e10000000301d765010000000267d160a100000001eca78081000000017184108100000003554bf02100000002a54da2e10000000317ba38210000000267bbeae1000000019a8300410000000133e352e100000001a64fe8210000000133e352e1000000007b2c0581000000067a1ee08100000005c5c30081000000045458b081000000035e161b4100000002e2ee6081000000022a23c2c100000001af0052c100000001eca335c100000001717b7b0100000001ec920ac10000000133e352e100000000b8b972c1000000007b2c058100000001aefc080100000001716a500100000000b8b52801000000007b237001000000007b237001000000000000000,0x14c18ecc012080000090048401002044800140400060030000080000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,9,3],⟨[0,1],[]⟩⟩,[(2100,.height 4),(2100,.height 5),(3977,.height 7),(6242,.vote 1 2),(32812,.vote 2 3),(19164,.vote 3 4),(13711,.vote 4 5),(6875,.vote 5 6),(10919,.vote 6 7),(74,.successor 3),(2026,.both 6 7)],0x10000000956a0a32100000008730f26410000000771b868c10000000692699401000000064ddcc0010000000566089b0100000005999826c100000004b1c401c100000003fd6411210000000349262401000000038555b08100000002d111174100000003ac02e6d10000000349271e5100000002ef2775810000000258de03f100000001e0aa49c1000000016887e4c100000003409c6fb10000000294e3d2d100000003048793b10000000258cef6d10000000190891b61000000012c66aad1000000019c0a6bb1000000012c66aad10000000078286a4100000005a21ca8c100000004399f80c1000000034952bce100000002d12258c1000000021cc2682100000001a498b02100000001e0c83ca1000000016897d88100000001e0ad8c21000000012c78fa5100000000b4454021000000007837104100000001a492040100000001687d280100000000b43e9401000000007829b801000000007829b801000000000000000,0x53060ec0012100000024052420040202240014040018006000020000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,9,5],⟨[0,1],[]⟩⟩,[(1664,.height 4),(1664,.height 5),(3151,.height 7),(18891,.vote 1 2),(32129,.vote 2 3),(18370,.vote 3 4),(8767,.vote 4 5),(5047,.vote 5 6),(8651,.vote 6 7),(59,.successor 3),(1605,.both 6 7)],0x10000000762c7290100000006ab19ad0100000005f36bb7210000000534fe310100000004f4821dd10000000439749cc1000000047690310100000003b822aae10000000322915171000000029a7f188100000002c3599aa1000000023b479ea100000002e9d7d571000000029a7f73e1000000025b04db9100000001dc1136f1000000017cda9261000000011da3926100000002e8d65a9100000002532614c1000000025b06493100000001dc1267a100000001467fa09100000000ee08e7a1000000013d61493100000000ee08e7a1000000005f36862100000003e7bfd5710000000358ed926100000002ca1ad571000000023b489261000000014d404311000000011da40c4100000001ac774311000000017cdbc311000000013d61493100000000ee08e7a1000000008ed24311000000005f368621000000017cdc0001000000011da50001000000005f370001000000008ed28001000000005f370001000000000000000,0x240004840000490c148200c00800000012380000000000001281259800001292c80000200000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,0,1,1,3,5,9,7],⟨[0,1],[]⟩⟩,[(1354,.height 4),(1354,.height 5),(3382,.height 7),(6650,.vote 1 2),(31174,.vote 2 3),(19345,.vote 3 4),(13798,.vote 4 5),(9798,.vote 5 6),(11790,.vote 6 7),(48,.successor 3),(1306,.both 6 7)],0x10000000732c7e0010000000685eaf20100000005ce11a5c10000000526b2d60100000004f23a6aa100000004429e6d81000000046ed989c100000003c1fc9bc1000000034847d7e100000002c227d70100000002e3667341000000025d46834100000002f632f4d1000000029f0d1f51000000026d53d3f100000001f8657b7100000001aaeb98c100000001460a66c100000002f63305b1000000023a164b81000000024403c9b100000001bde3c8d1000000015b95d5b100000000fc32d2d1000000015b95d5b100000000fc32d2d1000000007c48464100000002b94976c100000001d0db82c1000000010f2ae12100000000e86db0810000000135e7df2100000000c1b0cbd1000000007436e921000000004d79da4100000000e86df401000000004d79fc01000000004d79fc01000000000000000,0x6a01da1a6be09409010000000643024904000800008001210900920400001000002000000020000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,9,9],⟨[0,1],[]⟩⟩,[(4264,.height 4),(11305,.height 7),(58931,.vote 2 3),(7900,.vote 4 5),(6515,.vote 6 7),(6822,.nested 6 7),(4264,.slope 5 6)],0x10000000ac382280100000009061365010000000892085d0100000006b410be8100000007f462b281000000062ed0ce410000000725edea0100000005605c05c10000000691a6ee01000000040ac6580100000003c6964a0100000002f82181810000000720eaf48100000005bcf1ce0100000006288ea20100000004e33b8d41000000038da5df8100000002f4ff810100000006960c6b01000000054d992a81000000061c0df30100000004d39ab28100000003401723010000000271a25a8100000003401723010000000271a25a81000000010084f20100000004213d138100000002dbeda84100000003a73e9b810000000261ef304100000000f3f59d010000000079f72501000000032d4023810000000261ef304100000000f3f59d010000000449f238010000000355f5480100000003cff3c00100000002dbf6d001000000016dfb680100000000f3fcf001000000016dfb680100000000f3fcf001000000000000000,0xa3e208051ea44045221800380434462030004000000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,9,11],⟨[0,1],[]⟩⟩,[(3108,.height 4),(3108,.height 5),(3108,.height 6),(6615,.height 7),(1220,.vote 1 2),(59474,.vote 2 3),(9887,.vote 4 5),(13478,.vote 6 7)],0x10000000db3f51c010000000bebf063010000000b28f97f810000000960f4c68100000009cc19f98100000008364045010000000960f4c68100000007b693f181000000090a56b40100000006c0580e0100000006154fe001000000056ee2e501000000081ae9fa8100000006c0580e0100000006abd0ed81000000056ee2e50100000004bd0b8d0100000003a6de2c01000000063c10878100000004ccf77a8100000005e324db8100000004740bce8100000003371dc60100000002b771728100000003cd9ed38100000002b7717281000000017a836a0100000003d2206401000000037934b8010000000250cdd00100000001bc9a5c0100000001bc9a5c0100000000b1d75801000000026e71b4010000000215860801000000010ac3040100000000b1d7580100000000b1d75801000000000000000,0x28f00480a9c910004890298028d13202000800000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,0,1,1,3,5,9,13],⟨[0,1],[]⟩⟩,[(2343,.height 4),(2343,.height 5),(2343,.height 6),(4123,.height 7),(7750,.vote 1 2),(54332,.vote 2 3),(7641,.vote 3 4),(7360,.vote 4 5),(11764,.vote 6 7)],0x10000000a980558010000000958f5a80100000007a70e8e0100000006dad64801000000072a5849010000000601a0d0010000000667fede010000000548a26a01000000060afbd5010000000482a6d201000000047f887b01000000039cf7fe01000000052f2bdc0100000004c2912001000000043324d101000000039cf7fe010000000316e6b401000000025de84e01000000057b8f8601000000040bd2e60100000003e9df7e01000000031da7380100000002877a650100000001ce7bff01000000023b16bb0100000001ce7bff0100000000ebeb82010000000351182a01000000029e567201000000014f2b390100000001bee44c01000000014f2b39010000000086114a010000000218452801000000019233de010000000086114a0100000000c919ef010000000086114a01000000000000000,0x381000038080060110190030c000228188018000800000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,9,15],⟨[0,1],[]⟩⟩,[(2075,.height 4),(2075,.height 5),(2075,.height 6),(4762,.height 7),(9767,.vote 1 2),(55718,.vote 2 3),(5621,.vote 3 4),(6548,.vote 4 5),(11360,.vote 6 7)],0x10000000a6fe5208100000009358def8100000007bfd8fd8100000006c0df8d810000000746d5fc81000000062048b68100000006833a4d81000000055cad078100000006583b390100000004bd39f00100000004aa93c48100000003d20a6b0100000005a98d348100000004e5f1858100000004aa93c48100000003d20a6b01000000035b4ee9010000000297b33a0100000005a98d34810000000409d987010000000410d36a810000000311d9fa8100000002aca0e48100000001e905358100000002aca0e48100000001e905358100000001107bdc010000000251a98a010000000128d4c5010000000128d4c5010000000076bb820100000001643286010000000076bb82010000000076bb8201000000000000000,0x7040801c11003008c21a0043001034008008000000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,9,19],⟨[0,1],[]⟩⟩,[(2323,.height 5),(2323,.height 6),(2323,.height 7),(5666,.vote 1 2),(34060,.vote 2 3),(19603,.vote 3 4),(18994,.vote 4 5),(8021,.vote 5 6),(6688,.vote 6 7)],0x100000008913b490100000007c9d8ce010000000702765301000000063b13d801000000063b13d8010000000573b15d010000000573b15d0100000004ac4ee2010000000469d8b90100000003a2763e0100000003e4ec6701000000031d89ec0100000002989d9a0100000002562771010000000213b1480100000001d13b1f010000000213b14801000000018ec4f60100000002db13c301000000025627710100000002989d9a010000000213b1480100000001bb13bc01000000014c4ecd010000000109d8a40100000000c7627b010000000084ec5201000000025627710100000001d13b1f010000000213b14801000000018ec4f60100000000c7627b010000000084ec520100000000c7627b010000000084ec5201000000000000000,0x2c088000022208000000480248000000300a0029100000000040000000000c000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,0,1,1,3,5,9,23],⟨[0,1],[]⟩⟩,[(1913,.height 5),(1913,.height 6),(1913,.height 7),(7003,.vote 1 2),(33134,.vote 2 3),(21762,.vote 3 4),(18791,.vote 4 5),(8251,.vote 5 6),(5319,.vote 6 7)],0x1000000070e229b010000000669f0ea0100000005c5bf390100000005218d880100000005218d8801000000047d5bd701000000047d5bd70100000003d92a260100000003a26eeb0100000002fe3d3a010000000334f875010000000290c6c4010000000223504e0100000001ec95130100000001b5d9d801000000017f1e9d0100000001b5d9d801000000014863620100000002c781ff010000000223504e010000000223504e0100000001b5d9d801000000017f1e9d010000000111a8270100000000daecec0100000000a431b101000000006d767601000000017f1e9d01000000014863620100000000a431b101000000006d767601000000006d767601000000000000000,0x19c4800004880000020288800000000600002820000000000000000020000000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,9,27],⟨[0,1],[]⟩⟩,[(2896,.height 5),(2896,.height 6),(4542,.height 7),(9634,.vote 1 2),(58133,.vote 2 3),(4131,.vote 3 4),(10563,.vote 4 5),(7205,.vote 6 7)],0x10000000a12115a0100000008ea68e001000000076fe57601000000069b17ec01000000069b17ec0100000005c64a620100000006483cfc0100000005618dcf0100000006f947400100000005340ddc0100000004f17cd801000000042803b20100000004863306010000000404406c0100000003b1657c01000000032f72e20100000003824dd20100000002ad804801000000044bc6f8010000000376f96e0100000003f8ec080100000003241e7e0100000002a22be401000000021401d9010000000207ca68010000000185d7ce010000000103e5340100000002285e4001000000019e46b00100000000a5b5e00100000000f890d00100000000a5b5e001000000000000000,0x3922084210253000612461241090070c10490840803101000c0000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,9,31],⟨[0,1],[]⟩⟩,[(3845,.height 6),(2064,.height 7),(6801,.vote 1 2),(38130,.vote 2 3),(17462,.vote 3 4),(16845,.vote 4 5),(7915,.vote 5 6),(5014,.vote 6 7),(1923,.both 5 6)],0x1000000077c3ad44100000006d32c054100000006302e066100000005810e67410000000574ecc6f100000004c7d2c28100000004d7ff98410000000426da5e6100000003cf7c39e1000000032a78a051000000036d9eb9a100000002c48feaa100000002465ef771000000020b51c77100000001d85fd6e1000000019d52a6e100000001d044977100000001624576e100000002eb839aa1000000024476d101000000024e92d6a100000001d875f83100000001954e9fa10000000127482c1100000000ec34c00100000000b127900100000000761a6001000000016240caa1000000007610b6e100000000761f5ce1000000000000000,0x11000051c00048024200904490001890008908000a00400040000400000000c0000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,9,37],⟨[0,1],[]⟩⟩,[(4061,.height 6),(4868,.height 7),(37976,.vote 2 3),(23546,.vote 3 4),(22591,.vote 4 5),(119,.successor 1),(1394,.nested 2 3),(697,.successor 3),(3245,.both 4 5),(1503,.successor 5)],0x1000000091d0621d10000000845b41de100000006c490df1100000006041eadc10000000583e91a5100000004833b53f100000005237b19210000000422d497b10000000422d26791000000034235468100000003022c5c910000000281b44051000000052372349100000004c3461e610000000422c76b110000000362552bb10000000281b7c90100000001e14bab8100000003c2b868a1000000030233cbb1000000036251ac6100000002a1d4546100000001811bb3910000000120cac6210000000281bcbdc100000001e154f66100000000c08bfe01000000036237c391000000030207f5d10000000281a6c4c100000001e142a6e10000000120bc040100000000c07d58010000000120bfbb9100000000c084c721000000000000000,0x14180000044800381cb000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,0,1,1,3,5,9,39],⟨[0,1],[]⟩⟩,[(4086,.height 6),(4874,.height 7),(39664,.vote 2 3),(24030,.vote 3 4),(20663,.vote 4 5),(1362,.nested 2 3),(681,.successor 3),(3172,.both 4 5),(1469,.successor 5)],0x1000000093b78ebc1000000085f05318100000006b7ff6b41000000061688a601000000058522ae410000000490ed95610000000523ae4481000000042f7bcae1000000042f8b0141000000034c38f001000000030b42c9410000000289651a4100000005e4742cc100000004d1fbcb810000000469ab10b1000000036cc5cdc1000000028973c40100000001e716d30100000003c0c10201000000030b44ddc1000000035f4f378100000002a9d5b28100000001859e40410000000124345381000000029c993a6100000001e7196ca100000000c2d5ee01000000030b5ceb4100000001e7196ca1000000012440e50100000000c2d5ee0100000000c2d80281000000000000000,0x2100000088001c072800000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,9,45],⟨[0,1],[]⟩⟩,[(4096,.height 6),(5864,.height 7),(50089,.vote 2 3),(16185,.vote 3 4),(15378,.vote 4 5),(712,.vote 6 7),(261,.both 1 2),(1832,.nested 2 3),(3816,.both 4 5),(1768,.successor 5)],0x10000000a407bf4910000000940ab9f2100000007d4b228d100000006ea55e60100000006b6d355b1000000057e52ec110000000641acb3d100000005092a25c1000000050bf298a100000003a1f0730100000003a988dcc10000000321a6fa81000000061e65e0e100000005a93f3f010000000527a878d1000000043d48b98100000002ea0a540100000002687e44010000000493f0617100000003a98fd5c1000000041ec79b21000000033464eb0100000001d4c62ca1000000015f96f901000000030d47c8d10000000249f8b74100000000ea600001000000030d47c8d10000000249f8b74100000000ea600001000000015f962ca100000000ea66f901000000000000000,0xc0000800014430000000000000,6⟩,
  ⟨⟨[0,0,1,1,2,15],⟨[0],[1]⟩⟩,[(8536,.vote 1 2),(69520,.vote 2 3),(6130,.vote 4 5),(17,.both 4 5),(15798,.late 1 6)],0x10000000d4e91e6910000000b3ec78ca10000000a9654495100000008f181450100000007287cce310000000a1690b50100000007287cce3100000007351fac71000000057135f81100000009a230129100000008d186a1d1000000054a87a3d1000000054a87a3d10000000387114ba100000000010b53a1000000000000000,0x404d23001800000,5⟩,
  ⟨⟨[0,0,1,1,2,18],⟨[0],[1]⟩⟩,[(17965,.vote 2 4),(7900,.successor 1),(10534,.nested 2 3),(22078,.both 3 4),(14178,.successor 4),(27345,.late 1 6)],0x100000011a8917e9100000012023aae31000000102ff0fb110000000bc5b15d2100000009cf6e95010000000bc5bc99610000000a4d16b78100000005e2dd5261000000046a2cb3c10000000df1888d910000000d3e6b03a1000000075b890d71000000075b9718c100000002f16bfa0100000007b5208cf1000000075b92353100000002f16810c100000002f1734d01000000000000000,0x8000,5⟩,
  ⟨⟨[0,0,1,1,2,19],⟨[0],[1]⟩⟩,[(3910,.vote 2 3),(3063,.vote 2 4),(8959,.successor 1),(11945,.nested 2 3),(25037,.both 3 4),(16078,.successor 4),(31009,.late 1 6)],0x100000014ae0ffad10000001513ac21f10000001302e880110000000d5982c0b10000000b1ffb48010000000d59748d110000000bae4b76c100000006acb93f9100000005018cf22100000011bd4c0c410000000fac8a05f10000000857fbe1610000000857ea20e100000003565bd20100000008ffcd004100000003566daf2100000003565f7b81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,2,23],⟨[0],[1]⟩⟩,[(21731,.vote 2 3),(28203,.vote 3 4),(599,.successor 1),(16290,.both 3 4),(33178,.late 1 6)],0x100000017f66fca3100000017a82774f100000016020d1bb1000000116360d1e10000000f6f0327c10000000c1c12cc810000000a72906291000000099221c0a1000000079dce1f41000000184c5112c100000014e54564210000000e27dda0110000000b1fb0ca01000000076a75dc0100000003e8a1d741000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,2,27],⟨[0],[1]⟩⟩,[(25817,.vote 2 3),(22826,.nested 2 3),(11413,.successor 3),(39945,.late 1 6)],0x10000001cb2cacf0100000019a9853d2100000019827c33010000000ff1890c010000000cc13a700100000019827c33010000001542170c810000000cc13a70010000000990ebd401000000167936a12100000016522d97010000000990ebd4010000000ff19233c100000006609d38010000000660a48b01000000000000000,0x2000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,0,1,1,2,31],⟨[0],[1]⟩⟩,[(7702,.height 0),(56083,.vote 2 3),(7546,.vote 3 4),(28670,.late 1 6)],0x10000001745ae040100000017b1a46dc1000000147d5ef10100000010dd2b50010000000e14dc3d01000000100546c2010000000cd10568010000000cd1056801000000099cc40e0100000013398c3ec1000000100546c201000000099cc40e01000000099cc40e01000000066882b401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,1,1],⟨[0],[]⟩⟩,[(14728,.height 6),(16295,.vote 2 3),(12186,.vote 3 4),(15987,.vote 4 5),(10682,.vote 5 6),(261,.successor 1),(3392,.nested 2 3),(7109,.both 3 4),(8871,.nested 4 5),(10488,.nested 5 6)],0x10000000fa2fea8110000000f146e53c10000000e372728210000000ae5f69971000000097a179b6100000009caf21101000000080e2c2a41000000071b8bead100000005afa56ea10000000794c502d100000004bcf79ea100000004bd00908100000002d7c97a010000000887a62d61000000080e68798100000005367d52b100000004bd3820b100000005368644910000000443dfe7f10000000328d06301000000025ea0894100000004bd00fc51000000025e807e21000000025e89700100000000f29d60010000000a6c9d1811000000097a14482100000006a232697100000005afa21b6100000006007c910100000004bd055a4100000003ca651ad100000002d7cd4ea100000004bceeacd1000000025e6e2ea1000000025e77208100000000f28eba0100000006291ad31100000005afd9602100000003513ede7100000002d7f5ed610000000328d06301000000025ea08941000000016c0049d100000000f2afdaa100000002d7c9d04100000000f296382100000000f29d6001000000000000000,0x3508400c02000,6⟩,
  ⟨⟨[0,0,1,1,3,1,2],⟨[0],[]⟩⟩,[(11603,.height 6),(14679,.vote 2 3),(13940,.vote 3 4),(24687,.vote 4 5),(11559,.vote 5 6),(2560,.nested 2 3),(5365,.both 3 4),(6537,.nested 4 5),(9070,.both 5 6)],0x10000000b16f2a2d10000000baec166010000000aba6bdfe100000007c02d04710000000726f0aaa1000000071d2e40e1000000061450df810000000520826611000000044a90756100000005b8a81bd10000000393672f710000000393737fd1000000022541664100000006cc734081000000061463faf1000000042cc36ee100000003938955a100000003ef790f210000000337fe639100000002442e9d4100000001c9c792f1000000039367df4100000001c9b0af9100000001c9bcfff100000000b715ccc100000007bfc97fe10000000726fee021000000044a9977a100000003938492e100000002254f0f21000000039367df4100000001c9b0af9100000001c9bcfff100000000b715ccc1000000044aa7ad21000000022558116100000001c9ce130100000000b72375a100000002253d4c4100000000b711262100000000b71b0001000000000000000,0xf341c78400701e48000000000,8⟩,
  ⟨⟨[0,0,1,1,3,1,3],⟨[0],[]⟩⟩,[(11228,.height 6),(14765,.vote 2 3),(14157,.vote 3 4),(25077,.vote 4 5),(12001,.vote 5 6),(2477,.nested 2 3),(5192,.both 3 4),(6325,.nested 4 5),(8777,.both 5 6)],0x10000000abb2da8a10000000b293183810000000a61a9fea100000007800b400100000006ebc7b86100000006e247435100000005e20093c100000004f61410e1000000042710aba100000005897275110000000375e958110000000375e2b73100000002138a25e10000000693f3d5d100000005e1e63361000000040a093dd10000000375cdf84100000003ceb620d1000000031d36e5f1000000023149df5100000001bae262610000000375e2cea100000001baf01e0100000001bae97d2100000000b1292aa100000006ebdc29810000000427230de10000000375f07e910000000213952bc10000000375f51e2100000001bb026d8100000001bafbcca100000000b137d0a10000000426fce70100000002137b9c0100000001bae4f50100000000b1258a8100000002138c478100000000b130870100000000b12b3981000000000000000,0x79a0e3c2000e03c90000000000,8⟩,
  ⟨⟨[0,0,1,1,3,1,5],⟨[0],[]⟩⟩,[(8720,.height 6),(22811,.vote 2 3),(16498,.vote 3 4),(26124,.vote 4 5),(13259,.vote 5 6),(89,.successor 1),(2428,.both 3 4),(3956,.nested 4 5),(6114,.both 5 6)],0x1000000097b702901000000095280f061000000088eeebd810000000726ddf041000000063a55cf4100000004b5ffd48100000003d64c57a100000004b895044100000003cc062dc100000004154717110000000329ff87110000000216d7f2e100000001f2db15c100000004b5de1a21000000046b6350a10000000354542bb10000000309d2acb1000000029b9f18a100000002023c9fc10000000217a49de10000000194f754f10000000261636f610000000194f754f100000000ec8817a100000000aed487410000000414218fa1000000037f03b2410000000254ad2ae100000001bf8898010000000174ec34f100000000953207410000000209f2764100000001bf6d9c8100000000dfb018c100000000952489810000000095248981000000000000000,0x4000e6b018600070003cc61010040000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,0,1,1,3,1,7],⟨[0],[]⟩⟩,[(8713,.height 6),(21242,.vote 2 3),(18793,.vote 3 4),(26282,.vote 4 5),(11836,.vote 5 6),(167,.nested 2 3),(2628,.both 3 4),(4072,.nested 4 5),(6266,.both 5 6)],0x1000000091dcb3381000000094b4ab92100000008888f490100000006c92fde410000000628e67d4100000004bba291c100000003e2cb44a1000000048086658100000003bad533c10000000417071eb1000000031ba31011000000021b01bd6100000001e4a32ec1000000054da99821000000047a9500a100000003b0f882810000000309a0b9310000000297003121000000020419478100000002079eed11000000018de03e710000000266d44be1000000018dcdeef100000000eb2620a100000000a65f1441000000038f6a2c4100000001c7b7f701000000017bb55d710000000097e5064100000001c7bb19810000000097edea810000000097df4481000000000000000,0x407003878001c8078e1c004020000000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,1,9],⟨[0],[]⟩⟩,[(11377,.height 6),(21223,.vote 2 3),(17717,.vote 3 4),(27247,.vote 4 5),(8418,.vote 5 6),(3008,.nested 2 3),(1696,.successor 3),(3008,.nested 4 5),(6305,.both 5 6)],0x10000000c3e8932110000000bd75a14910000000afaaa1d6100000008e1ea9471000000079e0b7fc100000008c17457610000000734bb0cc1000000065d94ecc1000000051893022100000004a19f00d100000002f3513971000000043f22a011000000028e8f2ce1000000064fe39bd100000005e4508bd100000003ca713bd1000000035ede2bd100000004a4ffdd8100000003cefc937100000002d3fac371000000021f8d7d8100000002f34b1bd10000000144fedbd1000000021f8d7d8100000000dbb177a10000000552ae78e10000000433cdea11000000035ca7ca1100000002857e9b410000000219e6f50100000000d72c3da100000002cd29c0010000000219df50010000000142b9300100000000d726200100000000d7262001000000000000000,0x66a87808300769c243b4e84101a0800000000,7⟩,
  ⟨⟨[0,0,1,1,3,1,11],⟨[0],[]⟩⟩,[(6234,.height 5),(5421,.height 6),(20612,.vote 2 3),(19447,.vote 3 4),(30724,.vote 4 5),(11208,.vote 5 6),(2771,.nested 2 3),(813,.successor 3),(2771,.nested 4 5)],0x10000000c0e5d40c10000000be348cf810000000ad4bb560100000008f5a91fc100000007bc0735010000000905cf09010000000779bb294100000006b388a2c10000000569859a810000000462a96da100000002d64c9e0100000004829e94a100000002d57f8a010000000662969701000000058c08714100000004100a000100000003397bda4100000005137360c100000003de1993810000000328456b61000000024156282100000002d6579a810000000149fd8a0100000002415628210000000107ac000100000003dee129410000000252819a8100000001ef7094a100000000c6278a0100000001ef7e504100000000c632868100000000c6328681000000000000000,0x3354e02100e8e004769c8420408000000000,7⟩,
  ⟨⟨[0,0,1,1,3,1,13],⟨[0],[]⟩⟩,[(3078,.height 5),(6237,.height 6),(26646,.vote 2 3),(20458,.vote 3 4),(27763,.vote 4 5),(10261,.vote 5 6),(2721,.nested 4 5),(2836,.both 5 6)],0x10000000a67237a010000000a344978010000000943356001000000082242a02100000006fb592c01000000061ae737c100000004f6f91dc100000005dd61c64100000004b37cf8010000000341130c6100000002af1ce9c100000002af1ce9c1000000025fb35b8100000004f6f709410000000495a789810000000371bcb3c100000003106d34010000000355443b010000000290a98d41000000029a9b478100000001f571ad8100000001ec7b0b410000000129dfb5410000000129dfb54100000000ce88be81000000030a832b810000000247e2bc8100000000c2a1de810000000123ee7f4100000000c29eff81000000000000000,0x483800000e98076684101008000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,1,15],⟨[0],[]⟩⟩,[(2577,.height 5),(6488,.height 6),(25906,.vote 2 3),(20206,.vote 3 4),(28622,.vote 4 5),(10377,.vote 5 6),(2657,.nested 4 5),(3167,.both 5 6)],0x10000000a266d36e100000009f9c219310000000910120f2100000007ec651f0100000006d609f74100000005f6bd316100000004d9b9257100000005b25d0721000000049c01df61000000032e322921000000029fb10d91000000029fb10d910000000254a7ff210000000538ebc431000000047ae2797100000003bcd92eb100000002fecfe3f1000000034d7b5dd1000000028254e28100000002a31ddbe100000001ebbd755100000001e1bb8b310000000123b415310000000123b4153100000000cb593e610000000239f6244100000000bdf5826100000000be0b1f81000000000000000,0x120e0000074c076642102010000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group47 : List Query := [
  ⟨⟨[0,0,1,1,3,1,19],⟨[0],[]⟩⟩,[(3144,.height 5),(7536,.height 6),(14672,.vote 2 3),(15385,.vote 3 4),(34894,.vote 4 5),(14333,.vote 5 6),(879,.successor 1),(2515,.nested 2 3),(5272,.both 3 4),(1371,.successor 4)],0x10000000a7c4be2010000000a9184724100000009c87e898100000007acbc3c8100000006f8e7af01000000076f96a5c1000000069d2bb26100000005910f9d8100000004dd33db01000000077aa44c610000000533b2c5410000000533a52f2100000003756dec010000000541985d0100000004e7be5c810000000325ef678100000002cc0e32010000000325e4890100000002cadb674100000001be2978810000000164410e01000000045ba30a210000000299dde3c10000000299d04da10000000160c39e0100000003838ee0a100000001c1c9ba4100000001c1bc242100000000b3e6b001000000021bbed08100000000b3ede50100000000b3e30681000000000000000,0x611b10300044941001000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,1,23],⟨[0],[]⟩⟩,[(3526,.height 5),(5903,.height 6),(21023,.vote 2 3),(16639,.vote 3 4),(33947,.vote 4 5),(13194,.vote 5 6),(908,.successor 1),(3285,.both 3 4),(1575,.successor 4)],0x100000009d0f52b5100000009c02c5c810000000907432aa10000000773a7713100000006a9eee26100000005922cef1100000004c86dd221000000051659b711000000044c9a9a2100000005d0254ad100000004638e43a10000000334e27c0100000002b90f440100000004d190c151000000046cbff2a1000000033e056b3100000002d92e0e6100000002170260c100000001b5f802a100000001aa7a151100000001459c2a21000000036bf005510000000231cb3aa1000000017379a80100000000f7a6700100000001f86e2ba100000000c9c2640100000000c9c8f221000000000000000,0xca196080081928400000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,1,27],⟨[0],[]⟩⟩,[(62,.height 5),(5354,.height 6),(2283,.vote 1 2),(18503,.vote 2 3),(20652,.vote 3 4),(31441,.vote 4 5),(21655,.vote 5 6),(50,.nested 2 3)],0x100000007043a984100000006a26e95810000000607d62b01000000056b73fd0100000004d1372001000000044937738100000003ac79b80100000004391f9401000000039e2b9c010000000398d3cfc100000002fbb8b2010000000272fe4101000000026843ac010000000528ba1441000000042e1bc10100000003937fad0100000002fb08ea01000000026f720d0100000001d47a6b810000000264b7780100000001cb899a0100000002fbc0050100000001c8ad2e01000000013982ca0100000001325bbc010000000008e7a9c100000000038c34010000000003938701000000000000000,0x20000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,1,31],⟨[0],[]⟩⟩,[(4600,.height 5),(4600,.height 6),(22148,.vote 2 3),(18158,.vote 3 4),(37632,.vote 4 5),(12863,.vote 5 6)],0x10000000a482420010000000a482420010000000940ed50010000000839b6800100000007327fb00100000006aee4480100000005a7ad7801000000062b48e0010000000524121001000000045ea8f40100000003993fd80100000003993fd8010000000315a47001000000041cdb400100000003993fd8010000000315a4700100000002920908010000000292090801000000020e6da001000000020e6da001000000018ad238010000000292090801000000018ad23801000000018ad23801000000010736d001000000010736d001000000000000000,0x930000106400002000000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,1,33],⟨[0],[]⟩⟩,[(27879,.height 6),(32488,.gap 2 5),(6640,.both 3 4),(13962,.nested 4 5),(19031,.successor 5)],0x10000001390abdf81000000120e4be2c10000001190f168410000000830ce468100000006650fc4c10000000eb4f332810000000d7af2814100000004ecf43f8100000003b86881010000000bbed3440100000002c9a7e6010000000874c3b001000000011776f801000000187520d401000000160dee2dc10000000b938dba0100000009252aea8100000012daa1f801000000112db78d41000000077852d58100000005a122c9410000000f4bd47d810000000476b207810000000b378d300100000001fa496001000000122a3e0f810000001037acbc4100000006e4b2be8100000005261d60c10000000d5bae86810000000c3c001d4100000003ae01db8100000002869f41010000000a72b7bc010000000197dea6010000000742fa7001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,1,35],⟨[0],[]⟩⟩,[(27679,.height 6),(32890,.gap 2 5),(6581,.both 3 4),(13591,.nested 4 5),(19258,.successor 5)],0x1000000134fb238d100000011ee658f31000000117a5bad9100000007f3d7483100000006367b84f10000000e84e933510000000d6da6d24100000004bd4d20d100000003945365a10000000bc1ad274100000002b95b7d21000000087f17bb01000000010b04ef0100000018af1c30b100000015c04418910000000b8b7e721100000008d7f8342100000013018f987100000010f0209641000000077230b7f100000005655595c10000000f23b42b4100000004539fb3210000000b1db0180100000001e1da7e01000000102e1b86910000000504530df10000000c3868a941000000026f36c6a10000000a8278d84100000001943ede210000000759fb1c01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,3,1,37],⟨[0],[]⟩⟩,[(27575,.height 6),(11231,.gap 2 5),(7915,.both 3 4),(34609,.nested 4 5),(18669,.successor 5)],0x10000001963f600a100000013223aa241000000133c41e0e100000011f99ea2e10000000d1858cb210000001380c1c5310000000e5141b3610000000d23084c310000000934da876100000006bba259d100000003133993e100000003afae08010000000115eb76010000001ef1668bd100000017db8fe511000000169cde7f5100000010c85a25910000001829dc573100000012071dc36100000010e47358310000000c03071161000000096d4f0fd100000004dcbdea51000000057f0d140100000001fd9afc0100000010a9e840e10000000bd43165210000000bea6fe2310000000807d1196100000001e63025e1000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated47 : group47.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group48 : List Query := [
  ⟨⟨[0,0,1,1,3,1,39],⟨[0],[]⟩⟩,[(25775,.height 6),(32128,.gap 2 5),(5984,.both 3 4),(14681,.nested 4 5),(21432,.successor 5)],0x100000013827a324100000010eafc3aa100000010f0e79861000000080a173ec10000000614b089610000000ef012f1c10000000d43320e6100000004e742fa410000000386a0dc810000000ace1a4901000000021960390100000007d82e3d010000000093072901000000168d29754100000012c25630410000000a330a6bc100000007ccc5ab610000001186b772210000000e739d3c41000000069c2b64a100000004caab3be10000000c3a13b50100000003021a6f8100000008a3243f0100000000f8822a01000000055f80426100000002dcd39f81000000016f92fc01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,3,1,41],⟨[0],[]⟩⟩,[(26550,.height 6),(31044,.gap 2 5),(8284,.both 3 4),(14600,.nested 4 5),(19522,.successor 5)],0x10000001313bd3fa100000011f58b3e2100000011b7bd15a1000000083a86e7410000000676bd8cc10000000db23568c10000000ca71cc7e1000000046f1b74c10000000357270d810000000bfc9ab70100000002f6e8618100000007ea67c40100000000e1902401000000176308c9e1000000154f62c5a10000000afe61d74100000008be9422010000001144ad1b010000000f8e2d63e10000000687eb770100000004eb0e3fe10000000ed76c8f0100000004581289810000000a14a4880100000001922538010000000c936b70c10000000ba0d057e10000000368cf04c1000000025d19618100000006f05a1801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,3,1,43],⟨[0],[]⟩⟩,[(26490,.height 6),(31396,.gap 2 5),(8218,.both 3 4),(14281,.nested 4 5),(19615,.successor 5)],0x100000012ea364d7100000011e63e35d100000011aa417dd1000000080cf9fba1000000065525f7010000000d923bdae10000000ca3c3d431000000044e07eb61000000033f751ec10000000c0442a58100000002ee79eb4100000007fa2b690100000000dd2f89010000001754853661000000152c0426d10000000af02f5521000000088cd26c4100000011441786d10000000f79520431000000068efd1d5100000004c7f713b10000000ecd9211810000000446e2dd410000000a17465c0100000001896402010000000b980e73810000000249c80dc100000007047e5801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,3,1,45],⟨[0],[]⟩⟩,[(25269,.height 6),(31908,.gap 2 5),(7395,.both 3 4),(14199,.nested 4 5),(21229,.successor 5)],0x100000012f003880100000011161ae6c100000011272e1ae100000007b2f5d9d100000005eec2c3d10000000dbc592cb10000000ca130d2b10000000433bd0831000000030fe115610000000b64fcffc100000002669404e100000007c21f44010000000089f562010000001519800941000000131accefe100000009701544510000000761169dc10000000f7d6f9af10000000da139121100000005ada44681000000042c65cfb10000000cf035c1c1000000032100a0e1000000087c8be00100000000e72bb0010000000388385731000000026f8c2961000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,3,1,47],⟨[0],[]⟩⟩,[(25310,.height 6),(32142,.gap 2 5),(7403,.both 3 4),(13960,.nested 4 5),(21185,.successor 5)],0x100000012cf9d474100000011191cbe210000001126146101000000079650d41100000005dc31d2b10000000da0b4caf10000000c9ebf4c51000000041c2506f100000003010570e10000000b7622c8c10000000269baf8e100000007d22c2701000000008c813d01000000158fa831310000001325757701000000096ecf8f5100000007504ce8010000000ffc9584e10000000d9f7b9dd100000005a279c8e1000000041c9436d10000000d0abde2c10000000328ca1ae100000008913b490100000000ec08ce01000000025e075de1000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,3,1,51],⟨[0],[]⟩⟩,[(26645,.height 6),(30657,.gap 2 5),(6436,.both 3 4),(15915,.nested 4 5),(20348,.successor 5)],0x10000001462f3540100000011813ed0410000001159fcd40100000008e341730100000006c2f6fd610000000f755c71810000000d658d03c10000000581014b01000000040176fc010000000aed503001000000026fad518100000007be8bbd0100000000cc3f9901000000183009e191000000149338c3210000000b601dc8910000000887921b4100000012a5d6ff810000000ff9f5f4c1000000076141a10100000005399a36010000000d7e6f032100000003b091eca100000009aad79201000000016851360100000009f0e29b01000000018b56ba8100000006da352601000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,3,1,55],⟨[0],[]⟩⟩,[(25535,.height 6),(30628,.gap 2 5),(6375,.both 3 4),(15989,.nested 4 5),(21472,.successor 5)],0x10000001429a0ccf100000010fa268461000000111314a88100000008a8548611000000068496f7510000000f43687a710000000d29c906110000000549b3b2f100000003c68755e10000000a9eec4fc1000000022877946100000007796c6d01000000008a8f3101000000168ca40f0100000012e58031310000000a392c122100000007a18acfc1000000113a84dd710000000e4eb9b311000000066ea45ff100000004826227e10000000bf240c011000000030c191fb10000000835473f0100000000e87c9a010000000187977f61000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,3,1,59],⟨[0],[]⟩⟩,[(25953,.height 6),(30010,.gap 2 5),(7979,.both 3 4),(15796,.nested 4 5),(20261,.successor 5)],0x100000013bbe94a4100000011a42afea10000001193db8d8100000008b0bd881100000006b56149310000000e4daa27f10000000cb3369ad100000004dfe077f100000003945ac3e10000000b724fdbc100000002bba921e10000000786ba300100000000ba320401000000172f9fc241000000147064d9810000000af619a8110000000863903d31000000112a3373f10000000f043f02d1000000068e0f6bf100000004ab5c8be10000000db7abfbc100000003d2aae9e10000000940956c010000000145b2e80100000006b52f9c01000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated48 : group48.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group49 : List Query := [
  ⟨⟨[0,0,1,1,3,1,63],⟨[0],[]⟩⟩,[(25265,.height 6),(29990,.gap 2 5),(7538,.both 3 4),(16047,.nested 4 5),(21159,.successor 5)],0x100000013e71242b10000001133c85ed10000001150c9ed5100000008a510f1a10000000696cdf2c10000000e85faaee10000000cb511843100000004ef59ac61000000038de86bc10000000b0a024a810000000270caeb410000000755cdc601000000008b9e3001000000164f55eeb1000000134ea6d4510000000a388713a100000007bfdd4fc10000001083d795e10000000dde20e1310000000618690961000000044c9103c10000000c79bc0091000000032f7383410000000814765e0100000000eaf27c01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,3,2,1],⟨[0],[]⟩⟩,[(10020,.height 6),(14909,.vote 2 3),(15268,.vote 3 4),(21438,.vote 4 5),(20328,.vote 5 6),(1962,.nested 2 3),(4112,.both 3 4),(5010,.nested 4 5),(6952,.both 5 6)],0x1000000090b8c48810000000a9e952b01000000097b66ab01000000068399b681000000067d40c301000000062224a901000000058a8437010000000487fc6f81000000040b7026010000000513ea1741000000035ed2d641000000035ed7be810000000225f0e70100000005d669c90100000004f9696381000000030e405f4100000002d8347f8100000001af6bcc81000000030e32f80100000001af62a4c100000001af678d0100000000ccca590100000004a5335f01000000057b72ee0100000002ea0b2601000000034a175f0100000002ea0f130100000002bdbfff8100000001bb38380100000001a5111b0100000002bda94b01000000015ed8f7c1000000015edde001000000008c5c3501000000034a021a0100000001a502c001000000015ed97b01000000008c58b10100000001a4f80701000000008c515e01000000008c554b01000000000000000,0xc5018712000c001cce0080200000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,2,2],⟨[0],[1]⟩⟩,[(3033,.height 2),(28199,.vote 0 1),(6495,.vote 2 3),(5851,.vote 4 5),(8539,.vote 5 6),(4726,.nested 0 1),(1594,.nested 2 3),(6165,.both 3 4),(8590,.nested 4 5),(10892,.nested 5 6),(15917,.late 1 7)],0x10000000b9e0149b100000010549d01210000000d55e4a01100000008482701710000000967929c6100000008483b1c510000000967b0c4b100000006091457510000000698ce7ce100000008fc293211000000059d9a0421000000059db325c1000000035e9932010000000a9c9f5941000000086c716b91000000050de068e1000000050dfe913100000002cee07c61000000059d93321100000002cec5052100000002cede26c1000000011f8866010000000b4dfc0b7100000008fc34af71000000059da58191000000059dbea321000000035ea26321000000059d93321100000002cec5052100000002cede26c1000000011f886601000000075fa1d871000000059d9eaf7100000002ced0829100000002cee9a421000000011f919721000000035e86f541000000011f7b9e21000000011f8fb901000000000000000,0x8a00000,5⟩,
  ⟨⟨[0,0,1,1,3,2,3],⟨[0],[1]⟩⟩,[(15491,.vote 2 3),(10001,.vote 3 4),(8747,.vote 4 5),(6198,.vote 5 6),(4340,.nested 2 3),(9096,.both 3 4),(11081,.nested 4 5),(15376,.both 5 6),(19670,.late 1 7)],0x1000000102f1ba14100000011c67c1001000000117b57f1c10000000b653e02410000000bfb8108610000000b0aeded010000000a4e56e52100000007d1cc29410000000746532a8100000009b32bfcc1000000060ff59641000000060ffdb78100000003a32c00010000000ac15e83c10000000a4e36c741000000060fd731010000000574b7c2c10000000307e7c021000000060ffac9810000000307f57bc10000000307fd9d0100000001365f1e010000000c1ffc39810000000746632201000000061009fc2100000003a335d08100000006100d1901000000030807cb4100000003080fec8100000001366dc401000000074645298100000003a319d6010000000307f7922100000001365a488100000003a3365001000000013665450100000001366bc601000000000000000,0x100c084400000,5⟩,
  ⟨⟨[0,0,1,1,3,2,5],⟨[0],[1]⟩⟩,[(15320,.vote 2 3),(18937,.vote 3 4),(19762,.vote 4 5),(11477,.vote 5 6),(580,.nested 2 3),(4349,.both 3 4),(6494,.nested 4 5),(9858,.both 5 6),(13222,.late 1 7)],0x10000000c6039c5d10000000da70a8a610000000ccb41bea1000000095111b6b1000000092373d62100000006b6fffd9100000005f0b910410000000641f00e51000000057bac5461000000062b3438010000000491c0eb110000000332df82e100000002bdd92dc1000000074162c20100000006da937de10000000491b1d941000000030bd34ab10000000248d81d3100000003a7d5e1710000000248e144f1000000015ef2fda100000000e9f30f4100000005344bf211000000057ba79921000000030f1d58f100000002bdd326a10000000248e144f100000000e9f30f4100000002bdce6b6100000000e9ed082100000000e9f45b21000000000000000,0x288800000000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,2,7],⟨[0],[1]⟩⟩,[(17694,.vote 2 3),(19430,.vote 3 4),(18883,.vote 4 5),(8327,.vote 5 6),(599,.nested 2 3),(4495,.both 3 4),(6713,.nested 4 5),(10190,.both 5 6),(13668,.late 1 7)],0x10000000c757ab5310000000e1d00bde10000000d39cca2e1000000094beaac510000000972721b6100000006f0f204310000000623fa3241000000064d32a7f100000005ab146da100000006606fb53100000004b93b2fc1000000034e75912100000002d58ca641000000078026ee010000000715dab76100000004b941521100000003262fcb91000000025ca5fe4100000003c7613fd1000000025ca16a61000000016aca7fe100000000f1de6ec100000005aaf8606100000002d5792161000000025c8f1ae100000000f1cfc8c100000002d589062100000000f1d98fe100000000f1d5e661000000000000000,0x89000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated49 : group49.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group50 : List Query := [
  ⟨⟨[0,0,1,1,3,2,9],⟨[0],[1]⟩⟩,[(32267,.vote 2 3),(6131,.vote 3 4),(6612,.vote 4 5),(6491,.nested 2 3),(3697,.successor 3),(6491,.nested 4 5),(12293,.both 5 6),(24609,.late 1 7),(1408,.slope 5 6)],0x100000013b2e665210000001259a8f07100000011ac360fc10000000d025cf8a10000000b626547e10000000f07cab1b10000000cd0a888110000000a0a5bfcc10000000847f8d39100000009f98aa8d100000005c876edf100000007c49137210000000424039ad10000000c158787f10000000c07c8f15100000006bb07ed8100000008294b2db10000000488bcc8410000000659013c9100000002b8720e110000000488bcc84100000001d05144210000000ad3b53a51000000091154f19100000006b0810c710000000570cafec10000000488aa78c100000001d0429e210000000488ae664100000001d045c28100000001d045c281000000000000000,0x70000d613121c40000800000000,7⟩,
  ⟨⟨[0,0,1,1,3,2,11],⟨[0],[1]⟩⟩,[(30876,.vote 2 3),(8192,.vote 3 4),(7168,.vote 4 5),(6369,.nested 2 3),(3675,.successor 3),(6369,.nested 4 5),(13349,.both 5 6),(24003,.late 1 7)],0x1000000146a3137a100000012dfba9ee1000000122edbd7c10000000ddf55ca210000000c2f5c1c610000000fc9c7d7d10000000d587c95110000000ac58809f100000008e5a3a4d100000009c949ad1100000005ee5aa7f10000000801db20a10000000472c7c3d10000000c3c3c96e10000000c2f4e210100000006d8bcd2010000000801dd4ab10000000472c99181000000063a3ce39100000002ab3774110000000472c9918100000001c77bc82100000008e5b7c2110000000556a0bbc10000000472dbe10100000001c78a6e210000000472ddaec100000001c78bdf8100000001c78bdf81000000000000000,0x30001a22890c4000100000000,6⟩,
  ⟨⟨[0,0,1,1,3,2,13],⟨[0],[1]⟩⟩,[(40635,.vote 2 3),(12071,.vote 3 4),(14600,.vote 4 5),(5075,.nested 4 5),(10638,.both 5 6),(16982,.late 1 7)],0x10000000eca7569c10000000f85d2c4f10000000e6a54b1910000000afebda5c10000000a725ac1810000000aa4880a010000000918fb66e100000008b5625081000000074f117371000000061d36475100000004d7eceba100000004d7eceba100000003c381756100000008fe52c12100000008985c102100000005c25c59a100000004d7d3ce4100000003c36c879100000003a1e2f9610000000236e149610000000236e149610000000197bf32c10000000536cb3e6100000004411b9001000000016b0ec4c1000000016afe0681000000000000000,0x60001080000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,2,15],⟨[0],[1]⟩⟩,[(39367,.vote 2 3),(12794,.vote 3 4),(14346,.vote 4 5),(176,.vote 5 6),(5172,.nested 4 5),(10840,.both 5 6),(17305,.late 1 7)],0x10000000fc3bfa9010000000ffbc2cc610000000edadfab410000000be58c73010000000ac262c1010000000afd985f01000000094a487a81000000091e398c410000000781b52741000000063afade4100000004f481d78100000004f481d78100000003dd58f301000000092a4e592100000008c260638100000005de84178100000004ef7e7e0100000003d5d01dc100000003b39ede810000000241b0b8810000000241b0b881000000019f8525010000000455c2d4010000000171ea57010000000171ee2601000000000000000,0x80500000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,2,19],⟨[0],[1]⟩⟩,[(23026,.vote 2 3),(14798,.vote 3 4),(7986,.nested 2 3),(16738,.both 3 4),(7754,.successor 4),(8002,.late 1 6),(19716,.late 1 7),(1980,.slope 5 6)],0x100000012e4c22d0100000011fcb796010000001414b0d7410000000bfa160ac10000000c458337310000000bfa19ce810000000c4587ebe1000000074a9def810000000711849321000000102e460e41000000097caf9ee1000000097cb54481000000050650e0010000000d74be26410000000e80bbb14100000007cf2723c1000000076ff97ba10000000358c69d410000000b27f191e10000000593f435110000000593f8e9c1000000023b2cb4010000000b27f191e10000000593f435110000000593f8e9c1000000023b2cb40100000006b1948d81000000023b304341000000023b340701000000000000000,0x2a011000000000,6⟩,
  ⟨⟨[0,0,1,1,3,2,23],⟨[0],[1]⟩⟩,[(36699,.vote 2 3),(26684,.vote 3 4),(1527,.nested 0 1),(8021,.both 3 4),(3716,.successor 4),(6196,.late 1 6),(14742,.late 1 7),(2415,.slope 5 6)],0x10000000f872dbe010000000e6f7dac010000000eeaaa49410000000b0ebd07e10000000a9608de71000000081fce4de1000000079a2b73c100000006964c51c100000005f74c4ad10000000bbd5c076100000007fc7da0b100000005f743010100000004231444810000000a9608bd410000000a9607d5a100000006bc932b6100000003d97d57a100000002e31e812100000007b2d6105100000004cfc7e12100000002e3168b0100000001ecb9b20100000004cfc7e12100000001ecb9b20100000001ecb30221000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,3,2,27],⟨[0],[1]⟩⟩,[(29775,.vote 2 3),(17085,.vote 3 4),(2409,.nested 0 1),(8459,.nested 2 3),(7879,.both 3 4),(3650,.successor 4),(4628,.late 1 6),(20169,.late 1 7),(5946,.slope 5 6)],0x10000000fdc141ef10000000f5c7577010000000f5c7753610000000a40e21d110000000a0b3d0d210000000c9df81e310000000ba546c6b10000000702b905b1000000062188e0610000000cff73ef9100000006217a3a61000000087e92faa100000003c48210010000000aa26bb3610000000aa26c2c6100000005e870db2100000007e0b610b1000000038b7e74610000000845699041000000038b6fce6100000005e8888ea1000000025cfdee0100000005e89ade21000000025d0c9401000000025d08ea81000000000000000,0x18000008401020000000000,6⟩,
  ⟨⟨[0,0,1,1,3,2,31],⟨[0],[1]⟩⟩,[(31458,.vote 2 3),(39601,.vote 3 4),(4150,.nested 0 1),(4176,.late 1 6),(15135,.late 1 7),(5480,.slope 5 6)],0x10000000c95ff8b010000000cf2d456c10000000b54814c010000000a309f9e01000000092c0aa20100000008ce04cf0100000007ba91ac0100000006cd1aa801000000059213af01000000092c0aa201000000059213af01000000059213af01000000036995b20100000008a1d98261000000078d9f5301000000056528a9010000000450ed5401000000033cb1ff01000000056528a901000000033cb1ff01000000033cb1ff01000000022876aa010000000228855001000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated50 : group50.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group51 : List Query := [
  ⟨⟨[0,0,1,1,3,2,34],⟨[0],[1]⟩⟩,[(18612,.height 2),(4228,.height 3),(14385,.gap 3 5),(14890,.nested 4 5),(14637,.successor 5),(33249,.late 1 7)],0x10000001ea6045281000000279ac319a10000002147dac381000000164cd1850100000016e164cc41000000164cc2df0100000016e1527cc10000000dec5e07010000000dddeef58100000016e15ba4810000000dddf9f2010000000ddde3f901000000063d6c6e0100000022d464e4f10000001d1f0f7bc100000012b892318100000012b87c38810000000a6680f3c100000012b88735010000000a668a1b810000000a6677cc010000000428fcb80100000016f7037ea100000012b89231810000000a669343410000000a6680f3c10000000429040b010000000a668a1b8100000004290b5e010000000428fcb801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,2,35],⟨[0],[1]⟩⟩,[(19399,.height 2),(10764,.gap 3 5),(15519,.nested 4 5),(13141,.successor 5),(8636,.late 1 4),(32541,.late 1 7)],0x100000021206a540100000028e35dc7a100000022b0401dc1000000183053988100000017d930c5a1000000183044f28100000017d91e76210000000efc28e2810000000e741511c100000017d93559810000000e743089010000000e741a900100000006810ee201000000248d751f410000001e5a50226100000013833d20c100000013832727c10000000ad71a54a10000001383429f010000000ad73138010000000ad71ee881000000045613b00100000013832727c10000000ad71a54a10000000ad708052100000004560160810000000ad71ee881000000045613b0010000000456050a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,2,39],⟨[0],[1]⟩⟩,[(23629,.gap 2 5),(7706,.gap 3 5),(18433,.nested 4 5),(18433,.successor 5),(31798,.late 1 7)],0x10000000d3cd13b41000000176bc19861000000133391ece1000000062741fdc10000000a57d2b66100000009b6610fc10000000ecab98ce10000000453d2e7c100000006d9caf2810000000a81dcbc81000000036c4d7f0100000006fb6c91010000000198de69010000001e313c0ac10000001887eb4d410000000e7a547ee1000000135d18b9410000000a2bfa58e10000000e118aa10100000005e31d888100000009c3307b0100000002fcc05e01000000089736f66100000005266e4f8100000001b8f0dc01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,2,43],⟨[0],[1]⟩⟩,[(27800,.height 2),(22133,.nested 4 5),(11067,.successor 5),(134,.late 1 5),(38867,.late 1 7)],0x1000000293d5ec4810000002c432e03c100000025488c3c610000001b5bf2dd4100000018db0edf010000002621fdd301000000222d2b4ae1000000173768738100000014b684754100000018db0b35810000000c6d876f8100000014b67ef7010000000952267e010000002927a12041000000222d06abe100000014b6735e410000001bf64d06410000000f88d6fbe100000014b66de001000000095217d8010000000f88d268010000000636ba90010000000f88d6fbe10000000636be39810000000636ba9001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,2,47],⟨[0],[1]⟩⟩,[(28640,.nested 4 5),(14320,.successor 5),(3459,.late 1 5),(53580,.late 1 7)],0x10000002b766eb3010000002cd6c35461000000277d14ce01000000271331df010000002319d7fa01000000271331df010000002319d7fa010000002139841c010000001d402a370100000015f0302401000000118cf35001000000118cf350010000000d29b67c0100000028738680610000002319d7fa010000001d402a37010000001d402a370100000015f01dd481000000118cf350010000000d29b67c010000000d29b67c0100000008c679a80100000008c66b0201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,2,51],⟨[0],[1]⟩⟩,[(695,.vote 3 5),(24367,.gap 2 5),(7835,.gap 3 5),(17211,.nested 4 5),(17211,.successor 5),(32681,.late 1 7)],0x10000000d8f03b6410000001765283781000000134cfba9a100000006425db0410000000a324ed4a100000009f455a8410000000ed0c4caa10000000466a2944100000006c071b0810000000afe63660100000003b1bd60010000000763b5580100000001d60244010000001f2489e221000000195f77f7410000000e5fa21581000000141e80714100000009fed3d0810000000f822b86810000000682e74b810000000b215d4181000000037533540100000008f2ef7e0100000001c052820100000005724a7a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,2,55],⟨[0],[1]⟩⟩,[(2474,.successor 1),(31189,.gap 3 5),(1980,.nested 4 5),(4454,.successor 5),(59903,.late 1 7)],0x1000000281cc4ee81000000285a23006100000024fa46b3010000002393529c0100000020171cd9010000001a2b8758810000001708fa770100000015a21506010000001225d09d010000001ff397d4810000001ada355d0100000012025a3e810000000d2b00130100000030cae944010000002a6e27f9a100000021d3076d01000000197aa906810000001324d8b301000000212dce10010000001834d52901000000129739d1010000000c64d1360100000006f8a61e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,2,59],⟨[0],[1]⟩⟩,[(490,.height 2),(30468,.nested 2 3),(15234,.successor 3),(53808,.late 1 7)],0x10000002b1c2aca01000000271529730100000026cc8e600100000019ddaa7c01000000158e0e120100000026cc8e6001000000227cf1f601000000158e0e1201000000113e71a801000000227cf1f601000000113e71a8010000001cbd7e11010000000ceed53e0100000022c58d0901000000227cf1f601000000113e71a8010000001cbd7e11010000000ceed53e010000001cbd7e11010000000ceed53e01000000158e206181000000089f38d401000000089f477a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,2,63],⟨[0],[1]⟩⟩,[(32777,.vote 4 5),(5909,.gap 2 5),(5909,.nested 4 5),(5909,.successor 5),(49495,.late 1 7)],0x10000002a0cfaf601000000293292148100000025cffd166100000022ec5c4cc10000001ee0ad6981000000252df9900100000020f0fbb0610000001e0d5ae6c10000001a01ac03810000001a56336b01000000137c0598010000001522aa9d810000000e9d0432010000002032bff1610000001cd02af341000000158c53dee10000001732f8e4610000001043a937810000001522aa9d810000000e9d0432010000000fef21d00100000009be02cc01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated51 : group51.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group52 : List Query := [
  ⟨⟨[0,0,1,1,3,3,1],⟨[0],[]⟩⟩,[(12166,.height 6),(15514,.vote 2 3),(13961,.vote 3 4),(16125,.vote 4 5),(17598,.vote 5 6),(2834,.nested 2 3),(5940,.both 3 4),(7237,.nested 4 5),(8624,.nested 5 6)],0x10000000b8f2216010000000c9df71e410000000be0979a01000000081a19628100000007eb0cda810000000798af038100000006baf9aa41000000056fc4c60100000004c03632010000000655995ba100000003f57cf12100000003f57b4b41000000026014f20100000006bb06560100000003f58964a1000000039026e38100000001fabf4b8100000003f57e970100000001fabab7a100000001fab911c100000000caacc40100000007346be00100000007eb37c601000000048a0ff08100000004c059ca81000000046dfbf38100000003f59cfc4100000002aa68180100000002602fe60100000003f590e68100000001facd072100000001facb614100000000cabb6a0100000004c04a1e010000000260278c8100000001fac8734100000000cab9120100000002601ee80100000000cab5688100000000cab41701000000000000000,0x20c911081006001000000,6⟩,
  ⟨⟨[0,0,1,1,3,3,2],⟨[0],[1]⟩⟩,[(15360,.vote 2 3),(11392,.vote 3 4),(10864,.vote 4 5),(10076,.vote 5 6),(4028,.nested 2 3),(8443,.both 3 4),(10286,.nested 4 5),(12257,.nested 5 6),(17293,.late 1 7)],0x10000000e60389d710000001194b63ce100000010e1fe36610000000a2593f7910000000b415c642100000009ffb5a0010000000991220951000000070b0a33b100000006c0d573e100000009011a808100000005a0b9e03100000005a0af9ce10000000360719b8100000009910e714100000005a0a53401000000051090465100000002d056a01100000005a0ad403100000002d05fc7d100000002d055848100000001202988010000000b63d1d0e10000000b412e8e6100000006c0b6442100000005a090ad51000000036058dbe100000005a09f849100000002d0520c3100000002d047c8e100000001201e8b8100000006c0b4606100000003605aa1a100000002d044509100000001201bc4e100000003606111c100000001202317e100000001201ae201000000000000000,0x400220000000,5⟩,
  ⟨⟨[0,0,1,1,3,3,3],⟨[0],[1]⟩⟩,[(15849,.vote 2 3),(9574,.vote 3 4),(6845,.vote 4 5),(4072,.vote 5 6),(4902,.nested 2 3),(10275,.both 3 4),(12518,.nested 4 5),(14917,.nested 5 6),(21045,.late 1 7)],0x100000011452cdca100000012bec2396100000012baa6d8e10000000c1fa226c10000000d0206a6010000000c12e1f6e10000000b6afb57210000000858b5bde100000007fe6a3b910000000af49e5c6100000006d8b3cd9100000006d8a425c1000000041b62f7e10000000ba46fb30100000006d9357cc10000000629d80251000000036c98cc5100000006d93ac071000000036ca1f411000000036c94e841000000015ea5a0010000000db2792a610000000837e76d2100000006d936dc51000000041bf3fce100000006d93f5451000000036ca687f1000000036c997c21000000015ea949810000000837d40461000000041beb90a1000000036c8fa491000000015ea169e1000000041befc6c1000000015ea8bce1000000015e9e4d01000000000000000,0x400,4⟩,
  ⟨⟨[0,0,1,1,3,3,5],⟨[0],[1]⟩⟩,[(22838,.vote 2 3),(19845,.vote 3 4),(14176,.vote 4 5),(11289,.vote 5 6),(535,.nested 2 3),(4015,.both 3 4),(5995,.nested 4 5),(9101,.both 5 6),(12207,.late 1 7)],0x10000000b6d13a9710000000c1ebe6dd10000000bcfdddee1000000089a0c2a91000000086fea8e010000000632f99971000000057bed703100000005c7022111000000050ff4b28100000005b208f7c1000000043806eeb100000002f3fd79b100000002880231610000000653d296110000000437dfb61100000002cfe7f051000000021bee3781000000036006f001000000021c051ae10000000143fe8e1100000000d800bb2100000004ce08e081000000050fe7a18100000002d2ff92210000000287f28121000000021c051ae100000000d800bb210000000287e5702100000000d7f10ae100000000d8035a61000000000000000,0x400080000000000000,5⟩,
  ⟨⟨[0,0,1,1,3,3,7],⟨[0],[1]⟩⟩,[(22530,.vote 2 3),(20413,.vote 3 4),(14510,.vote 4 5),(9595,.vote 5 6),(554,.nested 2 3),(4153,.both 3 4),(6202,.nested 4 5),(9415,.both 5 6),(12628,.late 1 7)],0x10000000b82c2b5910000000c89bc5e510000000c382468210000000896ca0ff100000008ba633b810000000669dcd01100000005ac784d1100000005d2717551000000053ca9588100000005e42d5d41000000045d2d1071000000030e1e3911000000029e568e21000000068bb6c6f1000000045d23a71100000002e8d4ce31000000022e98c1c1000000037db44e41000000022e8f9a01000000014f3290b100000000df722f61000000053c9a7e01000000029e52ca61000000022e8f9a0100000000df722f61000000029e43efe100000000df6e6ba100000000df6718a1000000000000000,0x400000000000,5⟩,
  ⟨⟨[0,0,1,1,3,3,9],⟨[0],[1]⟩⟩,[(41755,.vote 2 3),(4850,.vote 4 5),(6621,.nested 2 3),(6621,.nested 4 5),(10125,.both 5 6),(3048,.late 1 6),(26001,.late 1 7),(980,.slope 5 6)],0x1000000134c9e5601000000117bbdd151000000106f2b85c10000000e0c4d27010000000bcf47945100000011a18aeb310000000fcba1d4910000000cdcec82910000000ac25d6a910000000aff23e3510000000714a998710000000a850525a100000006688991d10000000aff250851000000074365dc010000000acb1edb3100000006aea30cc1000000074c09ed110000000398f7f99100000006aea30cc1000000037ef04f210000000b13e6cf71000000092333e83100000006c055897100000005700fdfc1000000049fec2ec100000001d9913721000000049fed53c100000001d992218100000001d9922181000000000000000,0x601a60412c10400000000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,3,11],⟨[0],[1]⟩⟩,[(40978,.vote 2 3),(5020,.vote 4 5),(6440,.nested 2 3),(6440,.nested 4 5),(12466,.both 5 6),(512,.late 1 6),(27550,.late 1 7),(594,.slope 5 6)],0x100000012cbbd3641000000110beae8a1000000100ebf1a810000000db18b25910000000b8f35b431000000130f97ff610000000fa0cdffa10000000d786e32710000000ab80f9bb10000000ab7c6563100000006fb8f63610000000a659120c100000006631c4b210000000ab7e65ca1000000071808cb810000000a903405e1000000068db8c891000000071ea684a1000000038566aca1000000068db8c89100000003718d814100000008f01895e10000000556df2591000000047f6fc79100000001cc864d41000000047f8fce0100000001cc9fec0100000001cc9fec01000000000000000,0x300d30209410400000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated52 : group52.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group53 : List Query := [
  ⟨⟨[0,0,1,1,3,3,13],⟨[0],[1]⟩⟩,[(37367,.vote 2 3),(14393,.vote 3 4),(15864,.vote 4 5),(2144,.vote 5 6),(4693,.nested 4 5),(9836,.both 5 6),(15702,.late 1 7)],0x10000000e6506f2c10000000f032dd9e10000000e698d69a10000000ae28d2ec10000000aa224c8c10000000a257018c1000000089a735e4100000008c5520d01000000077a042f0100000005a736e5a100000004ab794b4100000004ab794b4100000003d6da924100000007f2aa3d010000000553571b81000000047a734b41000000037add7341000000035bd259c1000000020c2a9dc1000000020c2a9dc1000000017905c38100000004d222250100000003eef94881000000014fa6f181000000014fab6581000000000000000,0x200300000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,3,15],⟨[0],[1]⟩⟩,[(37634,.vote 2 3),(14576,.vote 3 4),(15462,.vote 4 5),(1471,.vote 5 6),(4790,.nested 4 5),(10040,.both 5 6),(16027,.late 1 7)],0x10000000f38d373810000000f3d98be610000000ea0ca42810000000ba3c0f1810000000a9cf894810000000a533a5b8100000008c010b08100000008e227408100000007641a6b0100000005c523e04100000004bc3f028100000004bc3f028100000003cc6cac81000000081cafa401000000056f7fed0100000004921f6a81000000038d43ba81000000036d8f52810000000216fb20810000000216fb20810000000180cddd010000000403df73010000000156a1f70100000001569b8501000000000000000,0x40300000000000000,6⟩,
  ⟨⟨[0,0,1,1,3,3,19],⟨[0],[1]⟩⟩,[(22919,.vote 2 3),(12336,.vote 3 4),(8456,.nested 2 3),(17722,.both 3 4),(8210,.successor 4),(9561,.late 1 6),(19788,.late 1 7),(1008,.slope 5 6)],0x10000001435599e010000001555dccbe100000015433824010000000ce27d41c10000000cfe6b20f10000000ce2923f810000000cfe855e2100000007ec72e18100000007aff44fa1000000116fb8e7c10000000a596270610000000a5981ed01000000059fe19e810000000f5b43d5410000000844da90c100000007e01af8a1000000038b4348410000000bcfe571a100000005e7f2b8d100000005e80cf601000000025cd1fc010000000bcfd3222100000005e7e0695100000005e7faa681000000025cc3560100000007164bf881000000025cbcfe41000000025cd1fc01000000000000000,0x241101000,5⟩,
  ⟨⟨[0,0,1,1,3,3,23],⟨[0],[1]⟩⟩,[(36001,.vote 2 3),(27174,.vote 3 4),(8474,.both 3 4),(3925,.successor 4),(6789,.late 1 6),(15330,.late 1 7),(2308,.slope 5 6)],0x10000001187da32010000001052c8b7210000000fc1e30f010000000c728dc9c10000000b2ec321f100000009076c4261000000081091a131000000075d4161810000000658fbc8a10000000c72a30ec100000008814f7b6100000006590fa00100000004704159010000000b2eb8dc41000000071dba8dc10000000410fc69d1000000030cbc3f4100000008221d72a10000000515532451000000030ccd4101000000020888d6010000000515532451000000020888d6010000000208867a41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,3,27],⟨[0],[1]⟩⟩,[(31534,.vote 2 3),(13209,.vote 3 4),(9226,.nested 2 3),(8594,.both 3 4),(3981,.successor 4),(5124,.late 1 6),(21923,.late 1 7),(6409,.slope 5 6)],0x100000012dc690ca1000000114f64706100000010c159aac10000000c28a552610000000af49a18310000000eea1659810000000cbea2a6a10000000846d5d1a100000006badc22410000000e2d7eb86100000006badc2241000000094ec467410000000426f4b3010000000b9987a2410000000671c016c10000000897adf3a100000003dddda6410000000905aa308100000003dddda6410000000671c5eb410000000293ec6e010000000671c5eb410000000293ec6e010000000293e51b01000000000000000,0x100401000000,5⟩,
  ⟨⟨[0,0,1,1,3,3,31],⟨[0],[1]⟩⟩,[(37755,.vote 2 3),(34835,.vote 3 4),(4299,.late 1 6),(16840,.late 1 7),(6270,.slope 5 6)],0x10000000ef66c61010000000d7f1790610000000c673c1b810000000c999a65010000000a0a6a1f810000000aabca6101000000084effb801000000084effb80100000005f2350f010000000a0a6a1f8100000005f2350f0100000005f2350f0100000003956a66010000000844def20100000005e80cf60100000004b9a3f801000000038b3afa0100000005e80cf601000000038b3afa01000000038b3afa01000000025cd1fc01000000025cc35601000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,3,3,35],⟨[0],[1]⟩⟩,[(18369,.height 2),(270,.successor 1),(15235,.gap 3 5),(14695,.nested 4 5),(14965,.successor 5),(3134,.late 1 4),(33333,.late 1 7)],0x10000001e13fb118100000022949b106100000020c143cec100000015ddd81881000000168173f22100000015ddd81881000000168173f2210000000da7bc72810000000da00866c10000001694c85f010000000daf80f9010000000daf80f901000000062889c0010000001cbd73fee10000001279c3b3c10000001279c3b3c10000000a439dfba10000001279c932010000000a43a28f810000000a43a28f81000000041b0680010000001279d9acc10000000a43b04b210000000a43b04b21000000041b117c810000000a43b4df01000000041b152601000000041b152601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,3,39],⟨[0],[1]⟩⟩,[(14697,.gap 3 5),(18956,.nested 4 5),(16827,.successor 5),(8998,.late 1 4),(40522,.late 1 7)],0x100000020bae456810000001fedc5c0810000001fc730a4810000001d32effc010000001d21419e0100000015a955b681000000152f7bdd810000001221615c0100000011a7878301000000152f7bdd8100000011a78783010000000a97bfc38100000007f1d0bd010000001d211cff0100000017d546450100000011a7766c010000000d3d98d10100000011a7766c010000000d3d98d10100000007f1c21701000000054bd6ba010000000d3d98d101000000054bd6ba01000000054bd6ba01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,3,3,43],⟨[0],[1]⟩⟩,[(21830,.height 2),(4655,.gap 2 5),(21188,.nested 4 5),(12921,.successor 5),(39406,.late 1 7)],0x100000026a92dfa8100000025f5c73e410000002384beeb810000001986d1d18100000017adce8281000000234482d401000000208f04a60100000015948f1c0100000013bb8bcd0100000017adce82810000000bd6e56c8100000013bb8bcd0100000008e12b2701000000208f29450100000013bb9ce4010000001aa3ad67010000000eccb5ab0100000013bb9ce40100000008e139cd010000000eccb5ab0100000005eb7bde010000000eccb5ab0100000005eb7bde0100000005eb7bde01000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated53 : group53.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group54 : List Query := [
  ⟨⟨[0,0,1,1,3,3,47],⟨[0],[1]⟩⟩,[(1766,.vote 4 5),(30226,.nested 4 5),(15113,.successor 5),(52895,.late 1 7)],0x100000029615a318100000026344944e100000026009805010000002528668f8100000021c7a463010000002528668f8100000021c7a463010000001fec3285010000001c8b705881000000151cc22a0100000010e3ce880100000010e3ce88010000000caadae60100000021c7a463010000001c266334810000001c26633481000000151ccb51c100000010e3ce88010000000caadae6010000000caadae6010000000871e744010000000871ee9701000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,3,51],⟨[0],[1]⟩⟩,[(8497,.height 2),(13202,.gap 2 5),(21699,.gap 3 5),(56601,.late 1 7)],0x1000000256097538100000026d42f852100000022f3bfc7810000001bad4f1c8100000018839c65810000001bad4f1c8100000018839c658100000011f9ff92810000000f8d2806810000001e93a4f40100000014e05cbd0100000014e05cbd010000000b2d0d33010000002c62f404010000001e781f0e010000001e781f0e0100000012fa1a51010000002186fba70100000015e073d20100000015e073d2010000000ca6bc36010000000c20111d0100000004d9a0720100000004d9a07201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,3,55],⟨[0],[1]⟩⟩,[(6436,.successor 1),(27755,.gap 3 5),(5149,.nested 4 5),(11585,.successor 5),(49075,.late 1 7)],0x1000000218244c2210000001ef3f481e10000001e92ab51c10000001de8b57e210000001ace9ff8610000001519e75821000000122a4a3e4100000011805814210000000e663ee4e10000001a728665010000001621460f010000000e0a28fb010000000a64cefe0100000020d3846e210000001a58c11ac1000000128ebf19e10000000e0213e38100000018ab169901000000123aafa1810000000c91cae201000000086131ec010000000634276201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,3,59],⟨[0],[1]⟩⟩,[(3407,.height 2),(28673,.nested 2 3),(14336,.successor 3),(53584,.late 1 7)],0x10000002bdcccc10100000028398c04c10000002779eb7a810000001a5143fd8100000015ee62b701000000277a10198100000023172b298100000015ee78b001000000118b93c00100000023170a3401000000118b8170810000001d3dfbbe410000000d28aed00100000023170a3401000000118b8170810000001d3dfbbe410000000d28aed0010000001d3deaa7410000000d28a02a0100000015ee7d43e100000008c5c9e00100000008c5cd8981000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,3,63],⟨[0],[1]⟩⟩,[(33590,.vote 2 3),(14062,.gap 2 5),(52347,.late 1 7)],0x10000002851b83ac100000026f1af06e1000000243caaa9010000001c9e6678c1000000188958e701000000221e828bc10000001d404c650100000017c03052010000001378d89b010000001f2c2a5d010000001378d89b010000001766a384010000000e68584f01000000263e979a010000001766a384010000001b546e6d01000000118cfaa3010000002064eeb901000000118cfaa30100000014b19cf7010000000bb351c201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,3,5,1],⟨[0],[]⟩⟩,[(6789,.height 6),(4914,.vote 1 2),(28790,.vote 2 3),(20954,.vote 3 4),(16194,.vote 4 5),(11792,.vote 5 6),(373,.both 1 2),(1903,.both 3 4),(3545,.both 4 5),(4746,.nested 5 6)],0x100000008919e03810000000751af2c8100000006cc4f3bc100000005b97384d100000004f8ce5d4100000003f2c48c41000000034376ba1100000003c343ccb100000003029e7641000000034389c6710000000273c65a0100000001e4dab7f10000000181536ba10000000282d933c100000002486a787100000001859c48d10000000124366bc100000001243e85f10000000074e6c20100000005e2675f610000000483cd71c100000003ab651bd10000000325335541000000021f29844100000001aa4f1311000000022a1c25b100000001a3ea304100000001e4d5f9e1000000014f85750100000000c099d2f1000000009785e7a10000000199107121000000015ea19e6100000000af4d62a10000000074de61010000000074e4dc61000000000000000,0xe31b530b2240120400018cb000020000000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,2],⟨[0],[1]⟩⟩,[(24634,.vote 2 3),(22541,.vote 3 4),(18636,.vote 4 5),(15070,.vote 5 6),(1881,.both 3 4),(3505,.both 4 5),(5524,.both 5 6),(8209,.late 1 7)],0x1000000084b84ea11000000085f35e35100000007f63294e1000000066de2b17100000005eaadff8100000004b087d6b100000004126d5d11000000046a474eb100000003b930400100000003e46951a1000000030a7a6631000000027a73b05100000001fb3d69210000000316c6c411000000028e75ad8100000001d1e5fa11000000016d8f1971000000016d83cae100000000b0de868100000004926dff910000000481d9f461000000032733e58100000001a762865100000001a694ac8100000001e122a5a100000001504e15f100000000c04760110000000099805c21000000015ab2d121000000007393f44100000000738ae8a1000000000000000,0x1b4760102400809124420000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated54 : group54.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group55 : List Query := [
  ⟨⟨[0,0,1,1,3,5,3],⟨[0],[1]⟩⟩,[(26349,.vote 2 3),(22755,.vote 3 4),(17822,.vote 4 5),(9360,.vote 5 6),(2453,.both 3 4),(4570,.both 4 5),(7203,.both 5 6),(9489,.late 1 7)],0x100000009528ab69100000009609c1a1100000009060f2b21000000072942a47100000006a0f287c10000000507516f61000000045bee840100000004ce770d31000000040a525f410000000454237f51000000034950edc1000000028d7f8ac1000000020a5fe0e1000000037864089100000002fe67493100000001e5c54c710000000185b70c110000000185b8f84100000000a11982e100000005e08f9cc1000000041c8c7c4100000002281539f1000000022705d6a1000000027371ece100000001b691269100000000fabfc39100000000c82cdb2100000001c405eae10000000096ac20610000000096adaa21000000000000000,0x284c0484004a3080000000000000,7⟩,
  ⟨⟨[0,0,1,1,3,5,5],⟨[0],[1]⟩⟩,[(7924,.vote 1 2),(28720,.vote 2 3),(23011,.vote 3 4),(16588,.vote 4 5),(8510,.vote 5 6),(339,.both 1 2),(1729,.both 3 4),(3221,.both 4 5),(3872,.nested 5 6),(6085,.late 1 7)],0x1000000074446f321000000061611d0c100000005ddf7afc100000005212d47b10000000477a9c38100000002ff18d60100000002810ae1910000000363f5931100000002ba73660100000002c8aacee100000002461006b10000000184f1a6f1000000016771ba210000000261a14491000000022c8572e10000000180a21a31000000012306693100000001230b1b81000000007ea0fe0100000002e758d0b1000000027d25cb8100000001a8c21a11000000013e906c0100000001097d8bb1000000006a2fbe210000000173b1b741000000013e969121000000009f4abec1000000006a30efc1000000006a34b1a1000000000000000,0x120002065010cea001b8e000000008081220cc800000000000000000,8⟩,
  ⟨⟨[0,0,1,1,3,5,7],⟨[0],[1]⟩⟩,[(6531,.vote 1 2),(27662,.vote 2 3),(23897,.vote 3 4),(18639,.vote 4 5),(12983,.vote 5 6),(894,.both 3 4),(1665,.both 4 5),(2330,.both 5 6),(5400,.late 1 7)],0x100000006ab5c880100000005b2d70bb100000005729c6f410000000499930921000000042f192a21000000038f7a81810000000313f129b1000000035005ae8100000002d0fc04e100000002c78bf5f1000000024e87d2a1000000020758215100000001a9c91c6100000002330b0b5100000001b5acbeb1000000018ad5fcb10000000127398f0100000001274bcbc100000000b977524100000001493be12100000000a4960e21000000008935e1c10000000036da77e100000000a4ac79810000000036e11e610000000036ea3cc1000000000000000,0x19df440409407784b53004dc096a612002000009600000039dec0003916920dc000000010000000000000,13⟩,
  ⟨⟨[0,0,1,1,3,5,9],⟨[0],[1]⟩⟩,[(6677,.vote 1 2),(39872,.vote 2 3),(19537,.vote 3 4),(10295,.vote 4 5),(256,.both 1 2),(821,.nested 2 3),(667,.successor 3),(3745,.both 4 5),(6978,.both 5 6),(11152,.late 1 7)],0x10000000be746f6c100000009da9e2251000000096faba0e100000007a37639f100000006bd756fc1000000062438859100000004f17b89c100000005b1042341000000047e4deec1000000040b43fe9100000002fed8fad100000002feecefe1000000023f2389a1000000040b18867100000003982372b100000002febddca1000000023f135e9100000001590938a100000000e6050141000000040b7170010000000325602b11000000039843d50100000002b2395761000000015930b1f100000000e6176ce100000001590944d100000000e60a7da1000000000000000,0xc0c8213284018040000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated55 : group55.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [0,0,1,1,2,15,9,0,0,0,0,0,0] [0,0,1,1,3,5,9,45,0,0,0,0,0] 10 .many := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated3) (Vetted.join (Vetted.all validated4) (Vetted.all validated5))) (Vetted.join (Vetted.all validated6) (Vetted.join (Vetted.all validated7) (Vetted.all validated8)))) (Vetted.join (Vetted.join (Vetted.all validated9) (Vetted.join (Vetted.all validated10) (Vetted.all validated11))) (Vetted.join (Vetted.join (Vetted.all validated12) (Vetted.all validated13)) (Vetted.join (Vetted.all validated14) (Vetted.all validated15))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated16) (Vetted.join (Vetted.all validated17) (Vetted.all validated18))) (Vetted.join (Vetted.all validated19) (Vetted.join (Vetted.all validated20) (Vetted.all validated21)))) (Vetted.join (Vetted.join (Vetted.all validated22) (Vetted.join (Vetted.all validated23) (Vetted.all validated24))) (Vetted.join (Vetted.join (Vetted.all validated25) (Vetted.all validated26)) (Vetted.join (Vetted.all validated27) (Vetted.all validated28)))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated29) (Vetted.join (Vetted.all validated30) (Vetted.all validated31))) (Vetted.join (Vetted.all validated32) (Vetted.join (Vetted.all validated33) (Vetted.all validated34)))) (Vetted.join (Vetted.join (Vetted.all validated35) (Vetted.join (Vetted.all validated36) (Vetted.all validated37))) (Vetted.join (Vetted.join (Vetted.all validated38) (Vetted.all validated39)) (Vetted.join (Vetted.all validated40) (Vetted.all validated41))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated42) (Vetted.join (Vetted.all validated43) (Vetted.all validated44))) (Vetted.join (Vetted.join (Vetted.all validated45) (Vetted.all validated46)) (Vetted.join (Vetted.all validated47) (Vetted.all validated48)))) (Vetted.join (Vetted.join (Vetted.all validated49) (Vetted.join (Vetted.all validated50) (Vetted.all validated51))) (Vetted.join (Vetted.join (Vetted.all validated52) (Vetted.all validated53)) (Vetted.join (Vetted.all validated54) (Vetted.all validated55)))))))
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
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H2_R1_H1_R1.H4 := by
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
