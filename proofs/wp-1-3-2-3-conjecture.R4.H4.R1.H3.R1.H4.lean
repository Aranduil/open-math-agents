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
def tree0 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.leaf ⟨[0,0,1,7,7,15,15,63,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,79],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,111],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,127],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,191],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,255],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,0,1,7,7,15,15,79],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,15,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,15,111],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,15,127],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,0,1,7,7,15,23],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,7,7,15,31,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,31,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,31,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,31,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,31,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,31,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,31,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,31,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,31,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,31,31],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,7,7,15,31,47,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,175],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,191],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,255],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,0,1,7,7,15,31,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,31,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,31,127],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,0,1,7,7,15,47],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,7,7,15,63,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,63,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,47],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,7,7,15,63,63,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,63],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,7,7,15,63,63,127,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,5],true⟩ [⟨[],[0]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.reserve]],.reserve,.reserve],.reserve]],.reserve,.reserve],.split [.reserve,.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [0,0,1,7,7,15,15,63,1,0,0,0,0] [0,0,1,7,7,15,63,63,127,5,0,0,0] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,63,1],⟨[],[0]⟩⟩,[(47807,.height 9),(6344,.wait 7 8 7),(45849,.nested 8 9)],0x1000000349affbc4100000030f87ad8410000002e689acac10000002a58c5e4810000002a58c5e48100000023b910f0c10000001d300f31010000001d0e026301000000167f53d641000000167f53d6410000000fce987b810000001818da1301000000122ea5f741000000122ea5f7410000000c4471db81000000026d21c601000000007009a4010000002e9045d241000000282895b081000000282895b08100000021c0e58ec10000001b6fe8a1010000001b4ddbd30100000014f732184100000014f73218410000000e7e7b8f8100000016c8bd270100000011168ddd4100000011168ddd410000000b645e9381000000018d0e7e01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,2],⟨[],[0]⟩⟩,[(47797,.height 9),(6380,.wait 7 8 7),(45823,.nested 8 9)],0x100000033c17f41410000002dc6235ca100000030f98468c10000002a5a484e8100000027cac7780100000023bb0c34410000001d32a448010000001d106603010000001682490b410000001682490b410000000fd1edce810000001813c25d01000000122b0ec6c1000000122b0ec6c10000000c425b308100000002713755010000000070f404010000002e8c4652c10000002825843a8100000021bec222410000001b6ed438010000001b4c95f30100000014f6f2fd4100000014f6f2fd410000000e7f11c28100000016c0e651010000001110acbcc10000001110acbcc10000000b60732881000000018f4f4d01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,3],⟨[],[0]⟩⟩,[(47754,.height 9),(6384,.wait 7 8 7),(45862,.nested 8 9)],0x1000000334299e9010000002db5ad32410000002e59b11c810000002a4b78330100000027bb688a0100000023ad2fa0810000001d25bee6010000001d037b2201000000167654718100000016765471810000000fc6e9fd01000000180acde20100000012232b1f8100000012232b1f810000000c3b885d010000000268151401000000006c42d801000000282e29fb0100000021c602d4810000001b74b386010000001b526fc20100000014fb6a7d8100000014fb6a7d810000000e8221750100000016c6055a01000000111484038100000011148403810000000b6302ad01000000018f8f6401000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,5],⟨[],[0]⟩⟩,[(47413,.height 9),(7650,.wait 7 8 7),(44937,.nested 8 9)],0x10000003305ab2ec10000002deebdaee10000002d4e08a18100000028018972810000002a845da80100000023f6745e410000001d83ea99810000001d5adb520100000016e179ac0100000016e179ac01000000103f08be810000001759d9970100000011a6ce934100000011a6ce93410000000bf3c38f8100000002fa26e381000000008dad880100000027bffa00010000002178e77a410000001b4d3479810000001b2425320100000014f19a500100000014f19a50010000000e9600268100000015b0d0ff0100000010449cbf4100000010449cbf410000000ad8687f8100000001decbd381000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,7],⟨[],[0]⟩⟩,[(47372,.height 9),(7655,.wait 7 8 7),(44973,.nested 8 9)],0x10000003289b68e410000002d3e63aa410000002d3e63aa4100000027f310c64100000027f310c64100000023e969e8010000001d77cf17c10000001d4eb8f18100000016d6451ae100000016d6451ae10000001034bb1e01000000175135ad01000000119f39a841000000119f39a8410000000bed3da38100000002f1a724410000000089459a01000000217fb0b3010000001b52b8afc10000001b29a2898100000014f5d17fe100000014f5d17fe10000000e98ea500100000015b564df0100000010480ba74100000010480ba7410000000adab26f8100000001df1bf041000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,15],⟨[],[0]⟩⟩,[(47638,.height 9),(9082,.wait 7 8 7),(43280,.nested 8 9)],0x10000003210340be10000002cbd44e9e10000002cbd44e9e1000000276a55c7e1000000276a55c7e1000000221766a5e10000001e81b6d4e10000001be5d7db6100000017e0d8362100000017e0d83621000000113ff99761000000170c006401000000118757c401000000118757c4010000000c02af240100000003fe3c59e100000000f95de4010000001ac92ab08100000014a4fb03c100000014a4fb03c10000000e80cb5701000000141fe6b8010000000f17ed0a010000000f17ed0a010000000a0ff35c0100000002386bfd81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,23],⟨[],[0]⟩⟩,[(48901,.height 9),(8147,.wait 7 8 7),(42951,.nested 8 9)],0x100000032803a47110000002d0928a8110000002d0928a81100000027921709110000002792170911000000221b056a110000001c277fc1f10000001efbcba9d10000001867617f310000001600f63cb100000011a73d29510000001559337de1000000129808b9c100000010319d77410000000cd6d7e2810000000426f47d9100000001547634010000001a29d1c181000000143fa2b0e10000000e29b975010000000f44e137c10000000a2deb7a8100000001fde6fd41000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,31],⟨[],[0]⟩⟩,[(16960,.height 7),(37300,.height 9),(25399,.vote 8 9),(17735,.nested 8 9),(2604,.slope 7 8)],0x100000038255878b10000003214f45cb10000003214f45cb10000002c049040b10000002c049040b100000025f42c24b10000001f8e5ef91100000020c78add010000001b360082410000001a0e046a0100000015233fd8a100000014a06fafe1000000117e0d39c1000000108059b7410000000d1e8a60810000000aeeb96381000000045f84ae010000000e177278410000000a347425a1000000068f4186c1000000045f810481000000045f760801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,47],⟨[],[0]⟩⟩,[(19741,.height 7),(19741,.height 8),(19741,.height 9),(19468,.vote 8 9),(21308,.both 5 6)],0x10000003917ce5a4100000032796c254100000032796c25410000002bdb09f0410000002bdb09f04100000025697678010000001fc31989210000001a1fcbc941000000160fd8c50100000021e913dfc1000000160ff2060100000016c32058810000000d3cb7c98100000016c33999810000000d3cc46a010000000b07f90301000000046996ce0100000014ac4f75c10000000b07f903010000000bbb409681000000046996ce01000000046996ce01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63],⟨[],[0]⟩⟩,[(9896,.height 7),(9896,.height 8),(9896,.height 9),(54713,.vote 5 6),(15598,.vote 8 9)],0x10000001fb44d70010000001c62ec08010000001c62ec080100000019118aa00100000019118aa00100000015c0293801000000123f97bc010000001153a758010000000e0245f0010000000e0245f0010000000b0f44b0010000000d4585a00100000008d903c00100000008d903c00100000006a2c2d0010000000587a25801000000023640f0010000000587a25801000000023640f001000000023640f001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,79],⟨[],[0]⟩⟩,[(39193,.height 8),(39193,.height 9),(21614,.vote 8 9)],0x100000053391801010000004a7673cb010000004a7673cb0100000041b3cf950100000041b3cf950100000038f12b5f01000000302e872901000000302e872901000000276be2f301000000276be2f3010000001ea93ebd010000002992411d4100000022083c080100000022083c080100000019862d06010000000d23f6510100000008c2a436010000001185486c010000000d23f651010000000d23f6510100000008c2a43601000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,63,95],⟨[],[0]⟩⟩,[(41180,.height 8),(41180,.height 9),(17641,.vote 6 7)],0x10000005771373c010000004e3ce094010000004e3ce09401000000450889ec01000000450889ec010000003bd4334401000000329fdc9c01000000329fdc9c01000000296b85f401000000287fe3b0010000001eae763001000000287fe3b0010000001eae76300100000020372f4c010000001702d8a4010000000dce81fc01000000093456a8010000000dce81fc01000000093456a801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,111],⟨[],[0]⟩⟩,[(41340,.height 8),(41340,.height 9),(17320,.vote 8 9)],0x100000057c830dc010000004e8ab274010000004e8ab27401000000454d340c01000000454d340c010000003c0fb5a40100000032d2373c0100000032d2373c010000002994b8d4010000002994b8d40100000020573a6c010000002c24200801000000233e85a00100000022ac09a0010000001a010738010000000ddc3d9c01000000093d7e68010000000ddc3d9c01000000093d7e6801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,127],⟨[],[0]⟩⟩,[(42060,.height 8),(42060,.height 9),(15881,.vote 6 7)],0x1000000594f942c010000004fe8e2e4010000004fe8e2e4010000004682319c010000004682319c010000003d1b80540100000033b4cf0c0100000033b4cf0c010000002a4e1dc401000000295d7270010000001f564ef0010000002a4e1dc40100000020e76c7c0100000020e76c7c010000001780bb34010000000e1a09ec010000000966b148010000000966b14801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,191],⟨[],[0]⟩⟩,[(14846,.height 7),(62429,.height 9),(22726,.wait 7 8 7)],0x10000004cc7e08841000000442505874100000044250587410000003b822a86410000003b822a864100000032df4f85410000002a79718b810000002e6f6610410000002609881681000000260988168100000020f7bbfec100000018b9c17b010000001449d806010000001449d806010000000fd9ee91010000001c891991a10000000df4374e0100000008dfdd2681000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,255],⟨[],[0]⟩⟩,[(100000,.height 9)],0x10000006fc23ac001000000649534e001000000649534e00100000059682f000100000059682f00010000004e3b292001000000430e234001000000430e23400100000037e11d600100000037e11d60010000002cb417800100000037e11d60010000002cb41780010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,15,79],⟨[],[0]⟩⟩,[(29980,.height 5),(13211,.height 6),(36687,.height 8),(13415,.nested 6 7),(6707,.successor 7)],0x100000045f28844010000003d053452010000003d053452010000003417e060010000003417e060010000002b2a8c6e0100000024daeba9210000001ac9e556810000001656249ac100000016562a19010000000a0d2596010000001e279735c100000010c0a7d02100000010c0ac640100000006b378280100000010c0a7d02100000006b3747e8100000006b3782801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,15,95],⟨[],[0]⟩⟩,[(29278,.height 6),(51594,.height 8),(12752,.nested 6 7),(6376,.successor 7)],0x10000004b83043c0100000042794004010000004279400401000000396f7bcc01000000396f7bcc010000003065b79401000000286d94300100000029a8c98c0100000021b0a628010000001436ca18010000000f2917920100000021b0a6280100000019447c9e010000000f291792010000000a1b650c010000000a1b650c01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,15,111],⟨[],[0]⟩⟩,[(34538,.height 5),(55154,.height 8),(10308,.gap 5 7)],0x10000004ce82fc80100000042e213f40100000042e213f40100000038dbf8200100000038dbf820010000002ed5dc4c0100000029d2ce62010000001ac9a4a40100000015c696ba0100000022f2ea2801000000103013ca0100000025a30c4401000000127de7e2010000001bf08eb0010000000c53efec010000000a061bd401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,15,127],⟨[],[0]⟩⟩,[(79361,.height 8),(20639,.vote 6 7)],0x100000053488ebe810000004a6a056b810000004a6a056b81000000418b7c1881000000418b7c188100000038acf2c5810000002fce6972810000002fce69728100000026efe01f81000000237a254c010000001a9b9bf901000000237a254c010000001a9b9bf9010000001a9b9bf90100000011bd12a601000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,23],⟨[],[0]⟩⟩,[(1164,.height 6),(25408,.height 7),(61306,.vote 4 5),(12122,.slope 6 7)],0x100000013f4035e0100000010fbc83a0100000010fbc83a010000000e038d16010000000e038d16010000000b0b51f201000000051adbaa01000000039ebe18010000000222a08601000000047458b60100000002f83b2401000000047458b60100000002f83b2401000000000000000,0x8000000,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,0],⟨[],[0]⟩⟩,[(50882,.height 8),(5295,.nested 6 8),(43823,.nested 7 8)],0x100000033ae0e88010000002c9efde3810000002c9efde381000000258fed3f01000000258fed3f010000001e80dc9a810000001771cbf6010000001771cbf6010000001062bb5181000000135a0a40c10000000d0856c88100000002449a08810000000064efd8010000003182e764010000002aa64eab810000002aa64eab8100000023c9b5f30100000023c9b5f3010000001ced1d3a81000000161084820100000016108482010000000f33ebc981000000125db2a4c10000000c3e771881000000017aba5881000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,31,0],⟨[0],[]⟩⟩,[(47175,.height 7),(8253,.gap 5 6),(44572,.nested 6 7)],0x10000002a1d140e010000002a1d140e01000000239896440100000023989644010000001d14187a01000000168f9ab001000000168f9ab001000000100b1ce601000000115e0eeb010000000bc5afe80100000003022152010000000094f1e2010000002d6e5f7d0100000027345aa40100000027345aa40100000020fa55cb0100000020fa55cb010000001ac050f20100000014864c190100000014864c19010000000e4c4740010000000fe9b236010000000a9bcc240100000001d83d8e01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,31,1],⟨[],[0]⟩⟩,[(47437,.height 8),(7633,.wait 6 7 6),(44931,.nested 7 8)],0x10000002e1343fe110000002a7293da1100000027efd59d9100000023e405c4d100000023e405c4d10000001d5577af9100000016e5a38b2100000016bcab9f61000000104299800100000011abe9f2c10000000bf7bda08100000002fc8569c1000000008f64fc0100000027a59aee11000000215ebf56d1000000215ebf56d10000001b17e3bf9100000014efc2192100000014c6ca2d610000000e946a8c0100000010456d7cc10000000ad8f3a88100000001ddbb71c1000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,31,2],⟨[],[0]⟩⟩,[(47151,.height 8),(8112,.gap 6 7),(44737,.nested 7 8)],0x10000002cc760060100000026e261d6a10000002a02579281000000237d5b70c100000020fd63a7410000001cf85f4f010000001673632d410000001673632d410000000fee670b810000001160d389410000000bc3ed778100000002e46ec801000000008a215401000000274fb0ee81000000210fc576c10000001acfd9ff01000000148fee8741000000148fee87410000000e50030f8100000010078037410000000aafaacf8100000001d02c2001000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,0,1,7,7,15,31,3],⟨[],[0]⟩⟩,[(47506,.height 8),(9487,.gap 6 7),(43007,.nested 7 8)],0x10000002d7a5cf24100000027f7efea610000002891be0001000000247631d541000000220ef97ec10000001df36d54010000001770a8d2c10000001770a8d2c100000010ede45181000000115b763ec10000000be81e9a8100000003e85b4f0100000001016f5201000000202919f3410000001a270d1b0100000014250042c100000014250042c10000000e22f36a810000000ed7dff1c100000009e53ff681000000021ed9ba01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,31,5],⟨[],[0]⟩⟩,[(47474,.height 8),(9493,.gap 6 7),(43033,.nested 7 8)],0x10000002d0a51798100000027ef6024a100000027557a414100000022073c4b41000000246ed3d8c10000001decca1c01000000176ac05f41000000176ac05f4100000010e8b6a2810000001155707f410000000be2ff918100000003e4a3290100000000fe1db601000000202e1806c10000001a2b1d2501000000142822434100000014282243410000000e252761810000000eda26384100000009e6c42581000000021f319e01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,31,7],⟨[],[0]⟩⟩,[(47408,.height 8),(9505,.gap 6 7),(43088,.nested 7 8)],0x10000002c8fe2b3810000002743882381000000274388238100000021f72d938100000021f72d93810000001ddf037f81000000175e787381000000175e78738100000010dded67810000001149004b010000000bd865f20100000003dcd74f8100000000f73140010000001a33ab1601000000142eb8aa01000000142eb8aa010000000e29c63e010000000edf052b0100000009ea037201000000021fe16601000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,31,15],⟨[],[0]⟩⟩,[(13947,.height 6),(25105,.height 8),(18533,.vote 6 7),(31257,.vote 7 8),(11158,.nested 7 8)],0x100000026f7c94501000000229a7fe101000000229a7fe1010000001e3d367d010000001e3d367d0100000019dfed190100000015d0a04e8100000016bf220bc100000012b1a790410000000c78420481000000095a30990100000007cb226501000000031e0dc2010000000ae9427681000000095a37ec0100000004ad1f9f81000000031e151501000000031e0dc201000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,31,23],⟨[],[0]⟩⟩,[(19436,.height 6),(19436,.height 7),(19436,.height 8),(18749,.vote 4 5),(3506,.vote 7 8),(19436,.nested 4 5)],0x100000030eafbca010000002a66c73e010000002a66c73e0100000023e292b20100000023e292b2010000001de9628701000000142313b501000000205dd2a781000000142313b5010000000b72cda5010000000b72cda5010000000adc579401000000045823080100000014a2a666010000000adc57940100000004582308010000000458230801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,31],⟨[],[0]⟩⟩,[(15148,.height 6),(15148,.height 7),(15148,.height 8),(30371,.vote 4 5),(2628,.vote 6 7),(6410,.vote 7 8),(15148,.nested 4 5)],0x100000026bdf7060100000021a9cd3a0100000021a9cd3a010000001c95a36e010000001c95a36e0100000017edd27301000000104f93c1010000001a0ffdc90100000010c05bd301000000098a06b101000000098a06b1010000000876f054010000000362c6880100000008e7b866010000000362c688010000000362c68801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,0],⟨[],[0]⟩⟩,[(51425,.height 9),(11041,.nested 7 9),(37534,.nested 8 9)],0x100000037f348410100000030d890d2c100000030d890d2c100000029bdd9648100000029bdd9648100000022a321f6410000001b886a880100000020c6bc908100000019ac052241000000146db319c1000000128ea3a2a10000001152a837810000000bc2cc29010000000638443d41000000045bded78100000000a3140c010000003420cff9010000002d57a290c10000002d57a290c1000000268e752881000000268e7528810000001fc547c04100000018fc1a58010000001e3a6c608100000017713ef8410000001232ecefc100000010a81190010000000fbaf619810000000a7ca4110100000004a0921f410000000315b6bf81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,0],⟨[0],[]⟩⟩,[(32938,.height 8),(34268,.gap 6 7),(32794,.nested 7 8)],0x10000001deb50e9810000001deb50e9810000001952643001000000195264300100000014b977768100000010208abd0100000010208abd010000000b879e03810000000f5c0857810000000ac31b9e010000000255c490810000000191422b010000000b91d86c0100000007b94f680100000000083d60010000002252cd63010000001dbdff59810000001dbdff59810000001929315001000000192931500100000014946346810000000fff953d010000000fff953d010000000b6ac733810000000f3f3187810000000aaa637e0100000002412b20810000000180c76b010000000b7d3efc0100000007a8d4a801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,1],⟨[],[0]⟩⟩,[(51379,.height 9),(10980,.nested 7 9),(37641,.nested 8 9)],0x100000034ad37938100000030bef027810000002e0768bc0100000029a53568c100000029a53568c1000000228b7aaa010000001b71bfeb4100000020b3e59101000000199a2ad2410000001458052c8100000012807013810000001150f9eb410000000bbfec138100000006248faf01000000044cfa9601000000009dd064010000002d5af6018100000026902374c100000026902374c10000001fc550e80100000018fa7e5b410000001e3ca401010000001771d17441000000122fabce8100000010a6fee7810000000fc670f1410000000a844b4b81000000049a06b501000000031159ce01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,2],⟨[],[0]⟩⟩,[(45178,.height 9),(12032,.gap 7 8),(42790,.nested 8 9)],0x10000002d7e6c600100000027d8d767c10000002ad5fc7b0100000024976018810000002233426f810000001e58c3b601000000181a2753810000001cbc347a01000000167d98178100000011db8af101000000103efbb5010000000f3bc29f810000000a55633d01000000055e522c0100000003c1c2f0010000000088a4780100000027e673e70100000021ec29c0810000001bf1df9a0100000015f79573810000001a99a29a01000000149f5873810000000ffd4b4d010000000ea50e4d010000000de627738100000009441a4d010000000408b7000100000002b07a0001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,3],⟨[],[0]⟩⟩,[(45133,.height 9),(12044,.gap 7 8),(42823,.nested 8 9)],0x10000002d0621164100000027c7d094610000002860f635010000002487fd7f41000000222366fcc10000001e4a6e4701000000180cdf0ec10000001cafc2710100000016723338c100000011cf4fd6810000001034a400810000000f331ce0c10000000a4e228c81000000055431660100000003b985900100000000842de40100000021f3180b410000001bf79fc50100000015fc277ec10000001a9f0ae10100000014a3929ac10000001000af38810000000ea81a54810000000de8aa26c10000000945c6c4810000000409beac0100000002b129c801000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,5],⟨[],[0]⟩⟩,[(45108,.height 9),(12042,.gap 7 8),(42850,.nested 8 9)],0x10000002c940ed10100000027bc96bd4100000027235864810000002218cb8881000000247dc4eb810000001e40bb5e010000001803b1d0810000001ca79b0a01000000166a917c8100000011c6a84301000000102d87ef010000000f2ebe1a810000000a4a3acb01000000054c95280100000003b374d4010000000081342c0100000021f7c00f810000001bfb50980100000015fee120810000001aa2ca5a0100000014a65ae281000000100271a9010000000ea9eb6b010000000debbbac810000000947d27301000000040992ba0100000002b10c7c01000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,0,1,7,7,15,31,47,7],⟨[],[0]⟩⟩,[(45532,.height 9),(12575,.gap 7 8),(41893,.nested 8 9)],0x10000002d6193bb41000000284ae56741000000284ae56741000000233437134100000023343713410000001f492d1f010000001906da6b410000001d3896848100000016f643d0c100000012c487b78100000010aa16d5e10000000f5fdf9e410000000a8552f781000000063fe25001000000046fff6e0100000000d039aa010000001ba029a20100000015c5f3c3410000001a38639501000000145e2db6410000000febbde4810000000e83f7d7810000000d574f754100000008e4dfa381000000043752270100000002cf8c1a01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,15],⟨[],[0]⟩⟩,[(36687,.height 9),(29727,.gap 7 8),(33586,.nested 8 9)],0x100000023f333e5c10000001fd99448c10000001fd99448c10000001bbff4abc10000001bbff4abc100000017a6550ec100000014f50c26010000001314988b010000000feb32bb81000000125eb4d2810000000d766c8bc100000005d77fe68100000004202589010000000bb3172a010000000807dfb60100000000b170ce01000000122f48ee010000000d7e27ea81000000104a6268810000000bbad288c1000000041be5e38100000002bd43ed0100000009f77d270100000006a4fe1a01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,23],⟨[],[0]⟩⟩,[(22503,.height 7),(22503,.height 8),(22503,.height 9),(32491,.vote 8 9)],0x100000045943e15010000003e08cb66010000003e08cb6601000000367d58b701000000367d58b7010000002ef1e60801000000276673590100000027667359010000001fdb00aa010000001fdb00aa01000000192628f201000000141e8728010000000f16e55e01000000119ab643010000000c931479010000000507a1ca0100000015cbbd160100000010c41b4c010000000c93147901000000078b72af010000000507a1ca010000000507a1ca01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,31],⟨[],[0]⟩⟩,[(22255,.height 7),(22255,.height 8),(22255,.height 9),(33235,.vote 8 9)],0x100000044cff02d010000003d59c6b6010000003d59c6b60100000035e39d3f0100000035e39d3f010000002e6d73c80100000026f74a510100000026f74a51010000001f8120da010000001f8120da0100000018df34e20100000013e5c3e8010000000eec52ee0100000011690b6b010000000c6f9a710100000004f970fa010000001094cdec010000000c6f9a7101000000077629770100000004f970fa0100000004f970fa01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,47],⟨[],[0]⟩⟩,[(54682,.height 7),(22659,.height 8),(22659,.height 9)],0x10000005ff51d6f0100000054c8178f0100000054c8178f01000000499b11af01000000499b11af010000003e6e0bcf01000000334105ef01000000334105ef010000002814000f010000002c354d0101000000218711a00100000011b9f44f010000000ca9655d010000001e01352901000000159bdc018100000005108ef2010000001e01352901000000159bdc018100000005108ef201000000125564ca010000000c38eddc01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,63],⟨[],[0]⟩⟩,[(22521,.height 7),(22521,.height 8),(22521,.height 9),(17967,.vote 7 8),(14470,.vote 8 9)],0x1000000484fe0870100000040c2e2560100000040c2e256010000003935e425010000003935e4250100000031a8e5f4010000002a424dc76100000029708f040100000021e390d301000000232873e7e10000001c17061981000000140b4d48010000000f02a3d201000000119e511d010000000c95a7a7010000000508a976010000000f19fc62010000000508a976010000000508a97601000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,95],⟨[],[0]⟩⟩,[(16358,.height 8),(16358,.height 9),(61387,.vote 4 5),(5896,.vote 7 8)],0x100000022e22b0c010000001f3a27e8010000001f3a27e8010000001b9224c4010000001b9224c40100000017ea21a00100000013c9e1b90100000013d4688c01000000102c65680100000010121458810000000cd8ba10010000000c300a7801000000092407da010000000750064801000000057c04b60100000003a8032401000000057c04b60100000003a8032401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127],⟨[],[0]⟩⟩,[(9272,.height 8),(18027,.height 9),(68324,.vote 4 5),(4377,.slope 8 9)],0x10000001b7555470100000018684d6e0100000018684d6e01000000155b459501000000155b459501000000124e3dbc010000000f4135e3010000000f7f1e08010000000c72162f010000000bf93c5141000000095abbc20100000009748a34010000000667825b01000000061a1e5801000000049396c201000000030d0f2c01000000030d008601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,175],⟨[],[0]⟩⟩,[(50000,.height 7),(50000,.height 9)],0x1000000649534e00100000059682f000100000059682f00010000004e3b2920010000004e3b292001000000430e23400100000037e11d600100000037e11d60010000002cb4178001000000306dc420010000002540be4001000000165a0bc00100000010c388d0010000002540be40010000001bf08eb0010000000b2d05e00100000010c388d0010000000b2d05e001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,191],⟨[],[0]⟩⟩,[(50000,.height 7),(50000,.height 9)],0x1000000649534e00100000059682f000100000059682f00010000004e3b2920010000004e3b292001000000430e23400100000037e11d600100000037e11d60010000002cb4178001000000312c8040010000002540be4001000000165a0bc00100000010c388d001000000271d9490010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,255],⟨[],[0]⟩⟩,[(100000,.height 9)],0x10000006fc23ac001000000649534e001000000649534e00100000059682f000100000059682f00010000004e3b292001000000430e234001000000430e23400100000037e11d600100000037e11d60010000002cb41780010000002cb4178001000000218711a0010000002cb4178001000000218711a001000000165a0bc001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,31,63],⟨[],[0]⟩⟩,[(17495,.height 7),(2306,.height 8),(80199,.vote 4 5)],0x1000000127a03ca01000000104380ef01000000104380ef010000000e0cfe14010000000e0cfe14010000000bd67b3901000000076975830100000007697583010000000532f2a80100000007277bdd0100000004f0f9020100000000c5ecf2010000000083f34c0100000003e9126a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,95],⟨[],[0]⟩⟩,[(44920,.height 8),(54988,.vote 6 7),(92,.gap 6 7)],0x1000000322bd194010000002d26a5ac010000002d26a5ac01000000282179c401000000282179c401000000231c4ddc010000001e1721f4010000001e19c3c801000000191497e001000000140cca24010000000f0a4010010000000a14df20010000000a0a57d001000000000543a801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,31,127],⟨[],[0]⟩⟩,[(60600,.height 8),(39400,.vote 4 5)],0x1000000423cb5f8010000003b76ee50010000003b76ee500100000034b126a80100000034b126a8010000002deb5f000100000021dce6480100000021dce648010000001b171ea0010000001b171ea001000000145156f801000000145156f8010000000d8b8f5001000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,0,1,7,7,15,47],⟨[],[0]⟩⟩,[(31034,.height 7),(17246,.vote 4 5),(51708,.vote 5 6),(12,.gap 5 6)],0x1000000221a44bb010000001ea260ed010000001ea260ed010000001b2a7d1f010000001b2a7d1f0100000017b29951010000001156c33e010000000dde878c010000000a66fba20100000006f1272c0100000006efc79c010000000000afc801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,63,0],⟨[],[0]⟩⟩,[(51515,.height 8),(48485,.nested 7 8)],0x100000039928f4a010000003275e979410000003275e979410000002b5943a8810000002b5943a881000000243c9dd7c10000001d1ff807010000001d1ff80701000000160352364100000016035236410000000ee6ac658100000000ad60c401000000362fab76010000002f69b607410000002f69b6074100000028a3c0988100000028a3c0988100000021ddcb29c10000001b17d5bb010000001b17d5bb010000001451e04c410000001451e04c410000000d8beadd81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,0],⟨[0],[]⟩⟩,[(51515,.height 7),(48485,.nested 6 7)],0x10000003275e979410000003275e979410000002b5943a8810000002b5943a881000000243c9dd7c10000001d1ff807010000001d1ff80701000000160352364100000016035236410000000ee6ac658100000000ad60c401000000362fab76010000002f69b607410000002f69b6074100000028a3c0988100000028a3c0988100000021ddcb29c10000001b17d5bb010000001b17d5bb010000001451e04c410000001451e04c410000000d8beadd81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,1],⟨[],[0]⟩⟩,[(51464,.height 8),(48536,.nested 7 8)],0x10000003659efc60100000032686a46010000002fb21a22010000002b4cdc9c010000002b4cdc9c0100000024314ef2010000001d15c148010000001d15c1480100000015fa339e0100000015fa339e010000000edea5f40100000000a78aa0010000002f767a760100000028aeb21c0100000028aeb21c0100000021e6e9c2010000001b1f2168010000001b1f2168010000001457590e010000001457590e010000000d8f90b401000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,2],⟨[],[0]⟩⟩,[(51438,.height 8),(48562,.nested 7 8)],0x1000000356a809b810000002efd2d9ac1000000326188cc810000002b4689f501000000288fda9a01000000242b8b1d810000001d108c46010000001d108c460100000015f58d6e8100000015f58d6e810000000eda8e970100000000a490e8010000002f7cfcb88100000028b446550100000021eb8ff1810000001b22d98e010000001b22d98e01000000145a232a81000000145a232a810000000d916cc701000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,3],⟨[],[0]⟩⟩,[(51387,.height 8),(48613,.nested 7 8)],0x100000034e6ea15810000002eeec4f1e10000002f9c9f79c10000002b3a22e8810000002882b8c90100000024203c37c10000001d065587010000001d0655870100000015ec6ed64100000015ec6ed6410000000ed2882581000000009ebac40100000028bf37d88100000021f4ae89c10000001b2a253b010000001b2a253b01000000145f9bec41000000145f9bec410000000d95129d81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,5],⟨[],[0]⟩⟩,[(51354,.height 8),(48646,.nested 7 8)],0x10000003468b483810000002ee5722a410000002e37796c01000000287a397e010000002b321c77010000002418eb0c810000001cffb9a2010000001cffb9a20100000015e688378100000015e68837810000000ecd56cd01000000009af3f80100000028c64c970100000021fa9528810000001b2eddba010000001b2eddba010000001463264b810000001463264b810000000d976edd01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,7],⟨[],[0]⟩⟩,[(52688,.height 8),(47312,.nested 7 8)],0x100000035988cf0010000002fb52280010000002fb522800100000029d1b8100100000029d1b810010000002540b47c010000001e0ae330010000001e0ae3300100000016d511e40100000016d511e4010000000f9f40980100000001339e0001000000210c0b7c010000001a700930010000001a7009300100000013d406e40100000013d406e4010000000d38049801000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,15],⟨[],[0]⟩⟩,[(52490,.height 8),(47510,.nested 7 8)],0x100000033952594010000002db76556010000002db765560100000027d9a5180100000027d9a5180100000021fbe4da010000001de33bd2010000001b3b99010100000016b1aa2b8100000016b1aa2b810000000f80188501000000011cf538010000001a8c5c2a0100000013e9451f8100000013e9451f810000000d462e1501000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,23],⟨[],[0]⟩⟩,[(32010,.height 7),(32010,.height 8),(35980,.vote 7 8)],0x10000004064a45c01000000393d03e001000000393d03e001000000321563640100000032156364010000002aedc2e80100000023c6226c0100000023c6226c010000001c9e81f0010000001c9e81f0010000001576e174010000000727a07c010000000e4f40f8010000000abb70ba010000000727a07c01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,31],⟨[],[0]⟩⟩,[(32612,.height 7),(32612,.height 8),(34776,.vote 7 8)],0x1000000419aa998010000003a5096c0010000003a5096c001000000330683e801000000330683e8010000002bbc71100100000024725e380100000024725e38010000001d284b60010000001d284b600100000015de388801000000074a12d8010000000aef1c4401000000074a12d801000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,47],⟨[],[0]⟩⟩,[(31493,.height 7),(31493,.height 8),(16418,.vote 7 8),(20596,.gap 5 6)],0x10000003dd189316100000036c77df36100000036c77df3610000002fbd72b5610000002fbd72b56100000028b36777610000002332325a010000001b86034c0100000016c939aa010000002081309c010000001459b1a401000000070a0b3e010000000f29941501000000070a0b3e01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,0],⟨[],[0]⟩⟩,[(51445,.height 9),(41796,.nested 7 9),(6759,.nested 8 9)],0x10000003c042d10a100000034e907c56100000034e907c5610000002dcde27a210000002dcde27a2100000026b2bd2ee10000001f9797e3a10000001f9797e3a1000000187c729861000000187c72986100000011614d4d21000000032b02b6a10000000cf837960100000000a55dfc010000003827236681000000315ead1941000000315ead19410000002a9636cc010000002a9636cc0100000023cdc07ec10000001d054a31810000001d054a3181000000163cd3e441000000163cd3e4410000000f745d970100000001e370fc810000000bad7b9e01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,0],⟨[0],[]⟩⟩,[(32148,.height 8),(35933,.nested 6 7),(31920,.nested 7 8)],0x100000021629913c100000021629913c10000001ce686d3c10000001ce686d3c1000000186a7493c100000013ee6253c100000013ee6253c10000000f725013c10000000f725013c10000000bf7411d8100000000fd160a010000000a24389181000000000d0bd80100000025906443c1000000211ad7efc1000000211ad7efc10000001ca54b9bc10000001ca54b9bc1000000182fbf47c100000013ba32f3c100000013ba32f3c10000000f44a69fc10000000f44a69fc10000000bd01d958100000000e2fe5a010000000a0a20e181000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,0,1,7,7,15,63,63,1],⟨[],[0]⟩⟩,[(51403,.height 9),(41941,.nested 7 9),(6657,.nested 8 9)],0x100000038c2c1f66100000034d3929b61000000321c5f6a610000002db95231e10000002db95231e1000000269f11c8610000001f84d15ee10000001f84d15ee1000000186a90f561000000186a90f5610000001150508be1000000031bcfb8e10000000cf8dc618100000000a080de0100000031622529010000002a98252e810000002a98252e8100000023ce2534010000001d042539810000001d04253981000000163a253f01000000163a253f010000000f7025448100000001dc254f810000000bb7daa581000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,2],⟨[],[0]⟩⟩,[(51382,.height 9),(42023,.nested 7 9),(6595,.nested 8 9)],0x100000037ce7511a1000000316288f3e100000034c7e47ea10000002dae1945210000002af69cd62100000026944e0ba10000001f7a82d2210000001f7a82d2210000001860b798a10000001860b798a10000001146ec5f21000000031355ec210000000cfa08ac81000000009e2848010000003162b7a5010000002a98008f8100000023cd497a010000001d029264810000001d029264810000001637db4f010000001637db4f010000000f6d24398100000001d7b60e810000000bbdb81c81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,3],⟨[],[0]⟩⟩,[(51339,.height 9),(42057,.nested 7 9),(6603,.nested 8 9)],0x10000003749a34c810000003152cf61010000003200d4f0810000002da00dfe810000002ae7f7c081000000268730ce810000001f6e539e810000001f6e539e810000001855766e810000001855766e81000000113c993e81000000030adede810000000cf2bcff8100000000994b2a010000002aa1962c8100000023d55e91810000001d0926f6810000001d0926f681000000163cef5b81000000163cef5b810000000f70b7c08100000001d8488a810000000bc026ab81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,5],⟨[],[0]⟩⟩,[(34137,.height 9),(33576,.nested 7 8),(32287,.nested 8 9)],0x100000025b609b741000000220bdc122100000021986470810000001dc7b995810000001f95981c010000001addfdfdc1000000162663df81000000162663df81000000116ec9c141000000116ec9c1410000000da75721010000000257d3e8810000000a354224010000000069db9c010000001d844e10010000001901a1bfc1000000147ef56f81000000147ef56f810000000ffc491f410000000ffc491f410000000c69c44d0100000001841cb08100000009618aec01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,7],⟨[],[0]⟩⟩,[(34101,.height 9),(33597,.nested 7 8),(32302,.nested 8 9)],0x1000000255b6f22c1000000218bcbf3c1000000218bcbf3c10000001dbc28c4c10000001dbc28c4c10000001ad3905041000000161ce266c1000000161ce266c10000001166347d410000001166347d410000000d9fd485810000000251dccf010000000a30ec85810000000066f08a01000000190455e3410000001481203ec10000001481203ec10000000ffdea9a410000000ffdea9a410000000c6b02e7810000000183fbbb0100000009630b7181000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,15],⟨[],[0]⟩⟩,[(70776,.height 7),(17899,.height 9),(11324,.nested 8 9)],0x100000055eacf63010000004c01cc4a010000004c01cc4a010000004218c931010000004218c93101000000382fc618010000002eb2c17b010000002e10c3c1010000002478bf85010000002478bf85010000001a3ebd8f0100000005cab9a30100000012c248c4010000000178397a0100000029218986010000001fa3a44d010000001fa3a44d010000001625bf14010000000329f4a2010000000fd1d5d001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,23],⟨[],[0]⟩⟩,[(71141,.height 7),(17477,.height 9),(11383,.nested 8 9)],0x1000000558b7b65210000004ba419c7210000004ba419c72100000041bcb8292100000041bcb8292100000037d5568b210000002dc53f7a810000002e90cab7a10000002457fe346100000023b52869e10000001a1f31b12100000005ad98aaa100000012a01fa601000000015cb394010000002957f7d9810000001fcd8520410000001643126701000000032e2cf4810000000fe6b87e01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,31],⟨[],[0]⟩⟩,[(71394,.height 7),(17184,.height 9),(11423,.nested 8 9)],0x100000055536c32e10000004b6d2f8ce10000004b6d2f8ce10000004186f2e6e10000004186f2e6e100000037a0b640e10000002dacdb95010000002dd5b5a6a100000024412d23e1000000239dc4dd610000001a093c5aa100000005995ac82100000012887dd8010000000149a5a6010000001fea6343410000001657454d0100000003310960810000000ff5328c01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,47],⟨[],[0]⟩⟩,[(43760,.height 7),(28120,.height 8),(28120,.height 9)],0x1000000645b20b601000000592e1ad601000000592e1ad6010000004e0114f6010000004e0114f60100000042d40f1601000000378e25240100000037e11d60010000002cb41780010000002c22e51701000000218711a0010000000fb69928010000001415421c0100000006490a10010000001c1dc2f4010000001415421c0100000006490a100100000009c7f7a001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,63],⟨[],[0]⟩⟩,[(41951,.height 7),(29024,.height 8),(29024,.height 9)],0x10000006494f2f5010000005967f468010000005967f468010000004e3af5db010000004e3af5db01000000430df74e0100000037e0f8c10100000037e0f8c1010000002cb3fa34010000002cb3fa34010000002186fba7010000001037eaa00100000013d4871081000000067cc4400100000013d4871081000000067cc440010000000960749a01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,0],⟨[],[0]⟩⟩,[(50376,.height 10),(4908,.nested 8 10),(44716,.nested 9 10)],0x100000040daf9540100000039d6c43a0100000039d6c43a0100000032d28f200100000032d28f20010000002bce5a060100000024ca24ec0100000024ca24ec010000001dc5efd2010000001dc5efd20100000016c1bab8010000000fbd859e01000000132914af010000000cd465aa0100000001b51b6a01000000002b07a0010000003fc347c40100000038d4967a0100000038d4967a0100000031e5e5300100000031e5e530010000002af733e6010000002408829c010000002408829c010000001d19d152010000001d19d15201000000162b2008010000000f3c6ebe0100000012bd819f010000000c7e566a01000000015f0c2a01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,0],⟨[0],[]⟩⟩,[(47611,.height 9),(5101,.wait 7 8 7),(47287,.nested 8 9)],0x100000036a2cb598100000036a2cb59810000002ffe68e3410000002ffe68e341000000295a066d0100000022b5a3f6c100000022b5a3f6c10000001c114180810000001c11418081000000157a8f7ca10000000ec87c94010000001249def5c10000000c376d5681000000016456c2c100000000128a18010000003cceac33c100000036338ec98100000036338ec9810000002f98715f410000002f98715f4100000028fd53f5010000002262368ac10000002262368ac10000001bc71920810000001bc71920810000001539ac28a10000000e90de4c01000000121b85b9c10000000c12592681000000013f4292c1000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,0,1,7,7,15,63,63,127,1],⟨[],[0]⟩⟩,[(50950,.height 10),(5643,.nested 8 10),(43407,.nested 9 10)],0x10000003ecf29de810000003af13fe6810000003833956f8100000033e0b9b90100000033e0b9b9010000002cd0338b8100000025bfad5e0100000025bfad5e010000001eaf2730810000001eaf273081000000179ea10301000000108e1ad5810000001340dcf0c10000000cfa25f881000000026d0e7a81000000006cb808010000003864efb681000000318ac58d01000000318ac58d010000002ab09b638100000023d6713a0100000023d6713a010000001cfc4710810000001cfc47108100000016221ce7010000000f47f2bd81000000123110dcc10000000c20b5e88100000001939e6a81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,2],⟨[],[0]⟩⟩,[(50971,.height 10),(5678,.nested 8 10),(43351,.nested 9 10)],0x10000003df1174881000000378f7523a10000003afc2a170100000033eb308e41000000312dd2fec10000002cda37058100000025c93d7cc100000025c93d7cc10000001eb843f4010000001eb843f40100000017a74a6b41000000109650e2810000001340dcf0c10000000cfaf30c8100000002745dd101000000006f1f440100000038616e7f0100000031880498410000002aae9ab18100000023d530cac100000023d530cac10000001cfbc6e4010000001cfbc6e40100000016225cfd410000000f48f31681000000122b0ec6c10000000c1cb4848100000001961f4901000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,3],⟨[],[0]⟩⟩,[(50940,.height 10),(5685,.nested 8 10),(43375,.nested 9 10)],0x10000003d6ee052810000003782fcb201000000383270778100000033dff04e8100000031222138810000002ccfa10f8100000025bf51d08100000025bf51d0810000001eaf0291810000001eaf029181000000179eb35281000000108e641381000000133a919cc10000000cf5921881000000026dc59581000000006b93100100000031904776810000002ab5c1bf8100000023db3c088100000023db3c08810000001d00b651810000001d00b651810000001626309a810000000f4baae381000000122da1f4c10000000c1e6bf88100000001969f7581000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,5],⟨[],[0]⟩⟩,[(51399,.height 10),(7382,.nested 8 10),(41219,.nested 9 10)],0x10000003e4105ee0100000038bc6c4221000000380e9cb6c100000032501331c10000003507515f410000002ded28c38100000026d30027c100000026d30027c10000001fb8d78c010000001fb8d78c01000000189eaef041000000118486548100000012d69377c10000000cc46b16810000000350351d0100000000a01a54010000003196c091410000002acca51f81000000240289adc1000000240289adc10000001d386e3c010000001d386e3c01000000166e52ca410000000fa4375881000000114651a5c10000000b84366e810000000210007501000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [0,0,1,7,7,15,15,63,1,0,0,0,0] [0,0,1,7,7,15,63,63,127,5,0,0,0] 12 .minima := by
  have v := (Vetted.join (Vetted.join (Vetted.all validated1) (Vetted.join (Vetted.all validated2) (Vetted.all validated3))) (Vetted.join (Vetted.join (Vetted.all validated4) (Vetted.all validated5)) (Vetted.join (Vetted.all validated6) (Vetted.all validated7))))
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .split [.reserve,.reserve,.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.leaf ⟨[0,0,1,7,7,15,15,63,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,15],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,7,15,15,63,23,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,23,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,23,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,23,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,23,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,23,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,23,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,23,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,23,79],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,23,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,23,111],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,23,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,23,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,23,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,23,279],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,23,287],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,23,319],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,23,351],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,23,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,23,447],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,23,511],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,15,63,31,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,31,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,31,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,31,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,31,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,31,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,31,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,31,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,31,79],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,31,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,31,111],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,31,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,31,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,31,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,31,287],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,31,319],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,31,351],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,31,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,31,447],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,31,511],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,7,15,15,63,47],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,7,15,15,63,63,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,79],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,111],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,127],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,7,15,15,63,63,191,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,191,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,191,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,191,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,191,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,191,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,191,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,191,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,191,79],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,191,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,191,111],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,191,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,191,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,191,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,191,319],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,191,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,191,447],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,191,511],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,191,703],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,191,767],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,191,959],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,191,1023],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,15,63,63,255,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,255,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,255,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,255,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,255,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,255,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,255,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,255,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,255,79],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,255,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,255,111],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,255,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,255,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,255,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,255,319],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,255,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,255,447],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,255,511],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,255,767],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,255,1023],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,7,15,15,63,63,319],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,447],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,511],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,7,15,15,63,79],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,111],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,255],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,7,15,15,79],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,111],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,15,127],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,23,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,23,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,23,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,23,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,23,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,23,31],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,7,15,23,47,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,23,47,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,23,47,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,23,47,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,23,47,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,23,47,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,23,47,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,23,47,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,23,47,87],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,23,47,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,23,47,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,23,47,175],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,23,47,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,23,47,255],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,7,15,23,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,23,87],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,23,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,23,127],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,31,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,31,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,31,7],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,7,15,31,15,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,31,15,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,31,15,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,15,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,15,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,15,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,15,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,15,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,15,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,15,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,15,143],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,15,159],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,15,175],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,15,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,15,223],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,15,255],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,7,15,31,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,31],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,7,15,31,47,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,31],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,7,15,31,47,47,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,47,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,47,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,47,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,47,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,47,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,47,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,47,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,47,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,47,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,47,175],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,47,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,47,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,47,303],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,47,319],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,47,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,47,431],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,47,447],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,47,511],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,7,15,31,47,63],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,7,15,31,47,95,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,95,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,95,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,95,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,95,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,95,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,95,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,95,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,95,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,95,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,95,175],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,95,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,95,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,95,351],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,95,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,95,511],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,31,47,127,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,175],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,255],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,383],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,511],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,7,15,31,47,175],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,255],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,31,63,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,31,63,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,31,63,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,63,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,63,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,63,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,63,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,63,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,63,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,63,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,63,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,63,255],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,7,15,31,95],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,31,127],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,47,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,47,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,47,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,47,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,47,23],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,7,15,47,31,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,47,31,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,47,31,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,47,31,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,47,31,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,47,31,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,47,31,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,47,31,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,47,31,111],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,47,31,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,47,31,159],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,47,31,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,47,31,255],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,7,15,47,47],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,7,15,47,63,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,47,63,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,47,63,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,47,63,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,47,63,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,47,63,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,47,63,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,47,63,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,47,63,111],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,47,63,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,47,63,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,47,63,255],false⟩ [⟨[0,1,2],[3,5]⟩]],.leaf ⟨[0,0,1,7,7,15,47,111],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,47,127],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,63,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,63,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,63,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,23],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,7,15,63,31,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,63,31,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,63,31,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,31,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,31,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,31,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,31,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,31,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,31,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,31,159],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,31,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,31,255],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,63,47,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,63,47,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,63,47,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,47,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,47,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,47,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,47,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,47,63],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,47,127],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,47,175],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,47,191],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,47,255],false⟩ [⟨[0,1,2],[3,5]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,63,63,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,5],false⟩ [⟨[0,1,2],[3]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,7],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,15],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,23],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,31],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,47],false⟩ [⟨[0,1,2],[3,5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,63],false⟩ [⟨[0,1,2],[3,5]⟩],.split [.leaf ⟨[0,0,1,7,7,15,63,63,127,3],false⟩ [⟨[0,1,2],[5]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,5],false⟩ [⟨[0,1,2],[3]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.reserve]],.reserve,.reserve],.reserve]]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [0,0,1,7,7,15,15,63,1,0,0,0,0] [0,0,1,7,7,15,63,63,127,5,0,0,0] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,63,3],⟨[0,1,2],[5]⟩⟩,[(1260,.vote 7 8),(8506,.wait 6 7 6),(45008,.nested 7 8),(45226,.late 5 9)],0x10000002592196dc100000025c5702b8100000021f96f29810000001bc80590810000001b9a5e1f010000001561589dc10000001561589dc10000000efaabab01000000157e6f0c010000001021f1a0010000001021f1a0010000000ac5743401000000022d51c581000000000c795c010000002553baa1c100000021c14d0b810000001b962020810000001b6878af010000001535afdbc10000001535afdbc10000000ed53f9701000000155902f8010000001002c23a010000001002c23a010000000aac817c0100000002145f0d81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,5],⟨[0,1,2],[3]⟩⟩,[(8477,.wait 6 7 6),(45122,.nested 7 8),(46401,.late 3 9)],0x10000002709cd13c100000026c6081f61000000231cfeda410000001cc90bfe410000001c9b8c6581000000164004456100000016400445610000000fb6fc8c81000000164831700100000010c870ea8100000010c870ea810000000b48b0650100000002a4ed1ac100000000492f5a0100000025581b5d6100000021d3a9c5410000001ba44e96410000001b76cefd81000000153fde8a61000000153fde8a610000000edb6e7e81000000156ca3620100000010117a898100000010117a89810000000ab651b10100000002128e66c1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,7],⟨[0,1,2],[3,5]⟩⟩,[(7655,.wait 6 7 6),(44973,.nested 7 8),(47372,.late 3 9)],0x100000027f310c641000000251ae52dc100000023e969e8010000001d77cf17c10000001d4eb8f18100000016d6451ae100000016d6451ae10000001034bb1e01000000175135ad01000000119f39a841000000119f39a8410000000bed3da38100000002f1a724410000000089459a01000000217fb0b3010000001b52b8afc10000001b29a2898100000014f5d17fe100000014f5d17fe10000000e98ea500100000015b564df0100000010480ba74100000010480ba7410000000adab26f8100000001df1bf041000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,15],⟨[0,1,2],[3,5]⟩⟩,[(32180,.vote 7 8),(8443,.wait 6 7 6),(20868,.nested 7 8),(34306,.late 3 9),(4203,.slope 6 7)],0x10000001d3f1ff5e10000001b2fcbd72100000019699f4fe10000001650e677b1000000156726e441000000123d9121e1000000123d9121e10000000dd816be910000000f04c1d0010000000c03ccc9010000000c03ccc9010000000902d7c20100000007825167910000000300edb4010000000bcda681b1000000093ac805e1000000093ac805e10000000655c47c910000000601f8b40100000004817a870100000004817a87010000000300fc5a010000000300ed0541000000000000000,0x20000,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,23,3],⟨[0,1,2],[5]⟩⟩,[(11900,.vote 8 9),(4449,.wait 6 7 6),(31063,.nested 7 8),(26141,.nested 8 9),(26447,.late 5 10)],0x1000000185eae0df1000000187f41591100000016459355d10000001236c672f1000000144a588c510000000fc879cc310000000e0c1db1b10000000b2eba04510000000e8df892610000000caae5e2810000000aee89c801000000089c60118100000001fb3a7491000000007f546f8100000012cff7ae810000000e7c40ba210000000a10a8be010000000bb29c7bc100000007d23e7681000000013978c5c10000000011826c0100000017fdff722100000015eda5f00100000011e79a432100000013fb2c5c810000000f820ed2610000000dc5b2b7e10000000af11040810000000e47eee2610000000c6d9d68810000000ab1414e010000000867d8cd8100000001cf131cc1000000005c4f97810000001289edfe810000000e3ef8402100000009dc217a010000000b86d66dc100000007af399e81000000011673edc1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,23,5],⟨[0,1,2],[3]⟩⟩,[(1386,.vote 8 9),(6195,.wait 6 7 6),(32596,.nested 7 8),(29733,.nested 8 9),(30089,.late 3 10)],0x10000001cdce3df710000001cb7b764910000001a54b4343100000015c4c7397100000017ea63cbb100000012e0599b91000000110e0f7d910000000db50f5831000000108d16d3010000000e6a86c7c10000000c983ca9c10000000a011a1701000000035e7ad171000000012e40b581000000142d5bc4810000000fa61317210000000afd8a56810000000bc860620100000007e1b5340100000001ac78d54100000000145ed8010000001c47adc09100000019eed9fc3100000015691c6d71000000178eb8ffb1000000128ede3b9100000010bc941d910000000d6dc36431000000103b9b73010000000e233ad3c10000000c50f0b5c100000009c3fd8f01000000032b8db571000000010583058100000013dbe064810000000f5ec723210000000ac06dce810000000b9573460100000007b8f784010000000183bb2541000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,23,7],⟨[0,1,2],[3,5]⟩⟩,[(6186,.wait 6 7 6),(32524,.nested 7 8),(30066,.nested 8 9),(31225,.late 3 10)],0x10000001e3d6b29a10000001c5d72f5410000001b971cec2100000016e48790210000001908e6e92100000013dc785261000000120b35e0610000000e8ed606210000001190b672810000000f4a3cad810000000d78fa3b810000000abe2fda0100000003f3916da100000001a616330100000014da3d4301000000103e883bc10000000b819f7f010000000c344b56010000000838f812010000000207ce05810000000042518a010000001a4b853a2100000015ba18a32100000017de77fc2100000012d3322a610000001101efb8610000000da6b8a3210000001087704a810000000e621f4a810000000c90dcd88100000009f73b3c01000000034dc594a10000000121731f0100000013d0f71b010000000f566ad8c10000000abaaae1010000000b8e7f7d0100000007b454fe0100000001832af181000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,63,23,15],⟨[0,1,2],[3,5]⟩⟩,[(28411,.vote 7 8),(21212,.vote 8 9),(8085,.nested 7 8),(4561,.both 8 9),(10106,.late 3 7),(13295,.late 3 9),(14331,.late 3 10)],0x10000002347be31010000002103c08f810000001f1038c5010000001aa19351310000001bc8b25be1000000175758dc2100000016ba08ecd100000013333142a100000013abc627f100000010f0ed1101000000106a1643e10000000d8d8779a10000000b4b41c09100000006c6bc4ae10000000fbcae49710000000c6c790d810000000a2a2ba4b1000000078786e73100000005a5a350e100000005a59ebd01000000024239e1a100000010778ed9e10000000e4e7155a10000000db12166510000000b4b66acf10000000aa2dea1710000000909227b5100000008824bae3100000006c6d9d4c100000005a5b10c8100000002424887a1000000078797bec100000005a5b159e100000003636d2841000000024248c5810000000242451c01000000000000000,0xd0000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,23,23],⟨[0,1,2],[3,5]⟩⟩,[(18421,.vote 7 8),(10605,.vote 7 9),(4026,.vote 8 9),(9429,.nested 7 8),(16973,.nested 8 9),(11787,.late 3 7),(28759,.late 3 10)],0x100000026c51cd4610000002455ddf1a1000000223d150e610000001d2e29c1610000001fd998dca10000001a94b9952100000018dc1811a100000015c044130100000015395624a1000000131dcc31e100000011a41d2ee10000000f2a277b610000000c87c593410000000742de0e6100000014a2f34d8100000010af506bc10000000d2c174f610000000a899f6e4100000007e7371d81000000069612858100000002a2667c0100000014a33363c100000010af875a410000000d2c4516210000000a89cd350100000007e75bbc8100000006962968e100000002a278cb810000000b6a8c9b8100000008c81cf7c1000000069617196100000003f39f384100000002a26a258100000002a2752201000000000000000,0x1000,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,23,31],⟨[0,1,2],[3,5]⟩⟩,[(26246,.vote 7 8),(13238,.vote 8 9),(8114,.nested 7 8),(16250,.both 8 9),(10142,.late 3 7),(812,.late 3 9),(25198,.late 3 10)],0x1000000227e50710100000020529c34010000001e73ff49010000001a1166bb510000001bb14c3ac1000000176cf1e54100000016460fc8810000001344f7f741000000132b3aea610000001100a558010000001003e388810000000d9a1d82410000000b55badd7100000006cd0dd6c10000000f9a1ab1310000000c77ed54d10000000a338f43e1000000078e8482e100000005aae3279100000005aad9ffd1000000024459f2410000000e5b8a1c410000000b55bd276100000009116a882100000006cd0fab8100000005aad9ffd1000000024459f241000000078e7c458100000005aadc49c1000000036689aa8100000002445bc7010000000244547401000000000000000,0x10000,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,23,47],⟨[0,1,2],[3,5]⟩⟩,[(27213,.vote 7 8),(14002,.vote 8 9),(1421,.both 6 7),(8475,.nested 7 8),(16537,.both 8 9),(7753,.late 3 7),(24600,.late 3 10)],0x10000001f2680f2b10000001d3531ff510000001b88e07fb100000017a4514051000000190fc3fa010000001515bbf10100000014884ad5c100000011a091b931000000115b9033c10000000f421bc8710000000ec8df67f10000000c71527ec10000000a5e849dc10000000638b297e10000000ecaa034310000000bda066281000000095505411100000006f68f68b1000000052f345651000000052f4b39b10000000212eb14a10000000c3c9e83410000000a5e5af1010000000786a89fc100000006389140e1000000052f38ea310000000212dc6ea1000000052f33dc710000000212d863a10000000212eab321000000000000000,0x400000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,23,63],⟨[0,1,2],[3,5]⟩⟩,[(27900,.vote 7 8),(12619,.vote 8 9),(8757,.both 6 7),(14011,.nested 7 8),(4574,.both 8 9),(18502,.late 3 9),(13638,.late 3 10)],0x10000001f4bd9c4810000001d5dd0fc010000001bb451608100000017dc3851a10000001967e5bf210000001574f248910000001474ab6a7100000011dc323af10000001182760aa10000000f8a37ad910000000eae8d38510000000c9b6cb8610000000a8184f6f1000000064db4e4410000000eff09dac10000000c190ec191000000097487ab4100000007228b77810000000540b8dfb10000000540bd73910000000219e214c10000000a819af251000000064dc67a210000000540cfc3110000000219f0bac10000000540c11f710000000219e504a10000000219e8ae21000000000000000,0x80000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,23,79],⟨[0,1,2],[3,5]⟩⟩,[(37586,.vote 7 8),(13007,.vote 8 9),(10979,.nested 7 8),(24703,.late 3 9),(13724,.late 3 10)],0x1000000251e03de8100000022cf575f6100000020d29c1d810000001c5ff0c9610000001d2442a901000000188a53c1c100000017ed45754100000013f064da810000001ad74b35610000001701ae2dc100000016649fe1410000001267bf46810000000abc870c010000000933e17801000000105c31bc010000000d4ae868c10000000a399fb1c10000000a399e794100000007ab3750210000000499f0bc0100000003114b28010000000e921e95610000000c452721c10000000ba818d5410000000933ddce8100000003114b28010000000499eb3dc10000000311477e81000000000000000,0x8800000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,23,95],⟨[0,1,2],[3,5]⟩⟩,[(37812,.vote 7 8),(11540,.vote 8 9),(11255,.nested 7 8),(25324,.late 3 9),(14069,.late 3 10)],0x1000000260ce1c58100000023af5c022100000021a5d6d2810000001d168b9ce10000001ddfccea0100000019284171c100000018874067410000001470b5f9810000001b84072de10000001795bd02c100000016f4bbf84100000012de318a810000000b019f0901000000096f1a9a0100000010c57adc010000000da073d2c10000000a7b6d65c10000000a7b6c2d4100000007dc91972100000004b78d4d01000000032508de010000000c941df9c1000000096f16f081000000032508de0100000004b787cec10000000325053481000000000000000,0x120000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,63,23,111],⟨[0,1,2],[3,5]⟩⟩,[(39477,.vote 7 8),(12845,.vote 8 9),(10595,.nested 7 8),(23839,.late 3 9),(13244,.late 3 10)],0x100000023d1adbe810000002197a9f7610000001facb9bd810000001b61e1b9610000001c1f55c90100000017ae99c1c1000000171709b541000000133dddba8100000019e6f7c5610000001633afcdc1000000159c1fc14100000011c2f3c6810000000a5c65ac0100000008e17bb8010000000ffc3b92810000000d06697f4100000009de1231c10000000a5c5f436100000007668d30210000000470bddc0100000002f5d3e8010000000b3fba154100000008e1780e8100000002f5d3e80100000002f5d03e81000000000000000,0x8800000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,23,127],⟨[0,1,2],[3,5]⟩⟩,[(39580,.vote 7 8),(12171,.vote 8 9),(10722,.nested 7 8),(24125,.late 3 9),(13403,.late 3 10)],0x1000000243fba5a0100000021fedf7901000000200e0b12010000001bb60381410000001c75bced0100000017f75d1381000000175dfbf0810000001378fd3a010000001a368d00410000001677e6928100000015de856f8100000011f986b9010000000a7c3d870100000008fcc70601000000102d5333010000000d2e69da8100000009fc605f810000000a7c30b5c1000000077d475d41000000047e63830100000002feed020100000008fcbfb30100000002feed020100000002fee5af01000000000000000,0x1100000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,23,191],⟨[0,1,2],[3,5]⟩⟩,[(8296,.vote 6 7),(37635,.vote 7 8),(14456,.vote 8 9),(6821,.wait 6 7 6),(3083,.nested 7 8),(9640,.wait 8 9 8),(20069,.late 3 10)],0x10000001593747e41000000145ef7cd61000000135546bf410000001129671ba100000012b1e533e1000000105619a1010000000f9669e4010000000eab2671c10000000c886f66e10000000b554a0dc10000000af5722f4100000009aa56de8100000009ff3021f10000000654708001000000088706cee10000000700b2ee01000000062b3770c100000003aad2bec100000002d557418100000004ff9433710000000254c08e01000000042b4ebef100000001aaef640100000001aae934c1000000000000000,0x4000000000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,23,255],⟨[0,1,2],[3,5]⟩⟩,[(51332,.vote 7 8),(17821,.vote 8 9),(9970,.wait 8 9 8),(20876,.late 3 10)],0x100000016bd3af101000000157c56a8810000001467f68d0100000012055168210000001248352c810000000fd82f46c10000000fa2ac43410000000d6829610100000010cd4b7a210000000ea02958c10000000e6aa655410000000c3023730100000008881d9581000000075017a781000000075023940100000006181da60100000004e017b80100000004e017b80100000003a811ca0100000003a811ca0100000002700bdc01000000026fffef81000000000000000,0x2000000000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,23,279],⟨[0,1,2],[3,5]⟩⟩,[(8789,.gap 6 8),(40802,.nested 7 8),(12028,.successor 8),(38381,.late 3 10)],0x100000023faf2ee0100000021acfb72210000001fb0dc17010000001a28ca0d41000000205eb20b010000001998a4ce8100000014a0b8038100000012d2979201000000141540474100000014808f97810000000f88a2cc810000000eb5f6ea0100000005467d19010000000320c58f010000002c423bdb2100000023a100ce810000001a862c4d410000001dbc457481000000159ce5824100000009d18d3d0100000005e3ee46010000001cb18138010000001602db31810000000f54352b0100000011199466810000000b6662ef0100000001f6e91e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,23,287],⟨[0,1,2],[3,5]⟩⟩,[(8779,.gap 6 8),(40814,.nested 7 8),(12313,.successor 8),(38094,.late 3 10)],0x100000023c8c44001000000217f3620c10000001f86e376010000001a02e8c941000000204d6a3701000000198755a781000000147eee1c8100000012c141180100000013f1510f410000001470e93e810000000f6881b3810000000ea6000001000000053517f90100000003102d83010000002d00282801000000236fc3d3810000001a5ce71dc10000001d8cbfed8100000015750e88c100000009a7ec800100000005c3335e010000001602b692810000000f53ebed01000000111addfd810000000b673ea90100000001f656a201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,23,319],⟨[0,1,2],[3,5]⟩⟩,[(8519,.gap 6 8),(41092,.nested 7 8),(13989,.successor 8),(36400,.late 3 10)],0x100000022966fd7010000002066ebb5010000001e8506470100000019188a9e010000001fdfe51b01000000191857590100000013ac0ef5010000001250c997010000001335a4040100000014292bc4010000000ebce360010000000e5559070100000004c1ae130100000002adb38d010000002bc47b2b010000002292009601000000195f8601010000001cdb9e7801000000149cdee80100000008a449370100000005025e22010000000f4a0d12010000000b7b20fe0100000001e7760a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,23,351],⟨[0,1,2],[3,5]⟩⟩,[(8109,.nested 7 8),(4054,.successor 8),(36823,.late 3 8),(51014,.late 3 10)],0x10000005140442a010000004bfa186c21000000476f3ac3010000003d473328210000003efa2a2b81000000347b245cc1000000331f2b8d4100000029fc1e8e010000003664dd37d10000002d7bd00a410000002c1fd42d8100000022fcc72e4100000014fe12f0810000000fbe8d4a0100000037faf0b4010000002d7be3924100000022fcd8454100000022fcd49bc10000001a3da0d4610000000fbe9bf0010000000a7f12a0010000000fbe8b75410000000a7f07a381000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,23,383],⟨[0,1,2],[3,5]⟩⟩,[(7220,.nested 7 8),(3610,.successor 8),(38268,.late 3 8),(50902,.late 3 10)],0x10000005225089e010000004cca5f7141000000482ddc08010000003de9391f810000003f6c88bc0100000034da6f810100000033a49637010000002a48564601000000376153c0810000002e82d3f3010000002c98919a01000000233c51a901000000152423d0010000000fdb1adc010000003914ed2e010000002e82d3f301000000233c51a90100000024ff584e810000001a6d3f13810000000fdb1adc010000000a9211e8010000000a92208e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,23,447],⟨[0,1,2],[3,5]⟩⟩,[(9805,.gap 6 8),(39866,.nested 7 8),(16390,.successor 8),(33939,.late 3 10)],0x10000001f8ffc90010000001d864c9be10000001bc4fbe70100000017f9fb3e010000001f66b3b70100000018a9a2488100000012c580bd8100000011ec90da010000001150bf534100000013095dc9810000000d253c3e810000000d64d2520100000004726dfd01000000021bbb630100000027c0f1da010000001f209f0a8100000016804c3b01000000188d7b40810000001105ae680100000007a482b30100000003ec296e0100000002310bee01000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,63,23,511],⟨[0,1,2],[3,5]⟩⟩,[(11499,.nested 7 8),(44250,.late 3 10),(44250,.late 5 10)],0x1000000587ab2db81000000587ab2db81000000513edfd74100000046b315ac8100000048c4c1cac10000003dce981b410000003bf23ed6f1000000326ac4b0c10000003c909249c1000000337ced044100000031ef65be61000000285da3aea100000024598c75810000001b1a09b20100000042d72270810000003757e497410000002b941ca9210000002c61bae7c100000020e27d0e810000001dac04140100000013c802b801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,31,3],⟨[0,1,2],[5]⟩⟩,[(5954,.vote 8 9),(6094,.wait 6 7 6),(31652,.nested 7 8),(27983,.nested 8 9),(28317,.late 5 10)],0x10000001a99fc91e10000001abcf4d141000000185af351810000001458b7c9c100000014a934c2c100000011a9a5a5c10000000fe4dc8fc10000000cc49826410000000f47fdba010000000d57a006410000000b92d6f041000000093146f70100000002fa7d274100000000e494d8810000000f3540fe410000000aaf6157010000000b689e390100000007a173020100000001a3a2088100000000131c94010000001a30df63e100000017fb646d810000001402b72fc100000014533428c1000000115d3355c10000000f986a3fc10000000c81b420410000000efb8b6a010000000d14bc00410000000b4ff2ea4100000008f7f13b0100000002cab5b54100000000be5bb0810000000ef25cf8410000000a760b9b010000000b38d6c701000000077b39da01000000017d68e081000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,31,5],⟨[0,1,2],[3]⟩⟩,[(6287,.wait 6 7 6),(32611,.nested 7 8),(30357,.nested 8 9),(30744,.late 3 10)],0x10000001d54a712f10000001d2e5649710000001abe309eb10000001665166a1100000016b7f830f100000013695ed9910000001196ddcd110000000e2685f971000000110edabbe10000000ed7e1c6810000000d0560ba010000000a59c7818100000003a0d43931000000015d92f7810000000fb4641d610000000b0a2fc7010000000bc68623c100000007e110688100000001b5c71a41000000001624f2010000001cb48b16710000001a4f77e4b10000001601702911000000165451eff10000001310cb1191000000113e4a05110000000dd904aa7100000010b646f3e10000000e8a6077810000000cb7df6b010000000a1758ab81000000036977dc3100000001314913810000000f66e2ce610000000ac7c0f1010000000b8f29c6c100000007b4c6848100000001897d3641000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,31,7],⟨[0,1,2],[3,5]⟩⟩,[(6856,.gap 6 8),(27086,.nested 7 8),(32132,.nested 8 9),(33926,.late 3 10)],0x100000020421844010000001e389b77c10000001d5d4a4501000000188c8b624100000018ed695b8100000014feb06901000000137b3884010000000f8c7f9181000000130535f1c1000000103b81d0810000000eb809eb810000000b8d77d10100000004a81de281000000023163d20100000010960ef7810000000bd5e8bd010000000c5aa57381000000085ea6110100000002559c48010000000066a74c010000001b5c05c90100000016be9a8c41000000171f788581000000136413390100000011e09b54010000000e25360781000000116a98c1c10000000ed43846810000000d50c061810000000a5981ed0100000003a77ba4810000000164153a010000000f2ec56d810000000aa1f2d9010000000b5a033581000000079157790100000001884db001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,31,15],⟨[0,1,2],[3,5]⟩⟩,[(5541,.vote 7 8),(24175,.vote 7 9),(10275,.nested 7 8),(17902,.nested 8 9),(11360,.late 3 7),(30005,.late 3 10),(742,.slope 6 7)],0x100000026f51a146100000024794461810000002255a3c5610000001e33a20c010000001dbb929f4100000019e5a5f101000000197ce156c1000000150287afc100000015cbce4c41000000125ef759c100000011f02376a10000000e745d65610000000c2c4c378100000006c34ff14100000010fe7bc1410000000d517692210000000ad20cb0c1000000081d8bce8100000006c346c98100000002b48a0a01000000136179e401000000106dc2ce010000001004fe33c10000000ce4e991c10000000c53eb29410000000a41593bc100000009d28558a100000007b1044c6100000006c33da1c100000002b482b70100000008e0dda341000000068e1d7921000000040eb397c100000002b477ba8100000002b47b6401000000000000000,0x9000,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,31,23],⟨[0,1,2],[3,5]⟩⟩,[(20790,.vote 7 8),(13912,.vote 8 9),(9197,.nested 7 8),(16555,.nested 8 9),(11496,.late 3 7),(28051,.late 3 10)],0x1000000265f0ded2100000023ff2a2a0100000021f39b0c210000001d168868910000001f2d90a3c10000001a8d7cdc4100000018dfb4724100000015d77ac3210000001553eeeb810000001345ad3d8100000011d54a99810000000f6af042810000000cd915eba100000007b5764c810000000e21fa64810000000b902676410000000890b6d6c1000000066c88abe1000000066c8418010000000291ce7001000000139d6fabc10000001046431c410000000cd9283b210000000a475ab58100000007b584f281000000066c91d3a10000000291d96c810000000890b6d6c1000000066c88abe100000003dabb26410000000291d219810000000291ce7001000000000000000,0x100,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,31,31],⟨[0,1,2],[3,5]⟩⟩,[(23325,.vote 7 8),(13607,.vote 8 9),(8883,.nested 7 8),(15989,.nested 8 9),(11103,.late 3 7),(27092,.late 3 10)],0x100000024f00505b100000022a4e9759100000020ab407cb10000001c17ef19f10000001d37f38dc100000019a51502c10000001805fc5cc100000015184c80610000001499406481000000129cfda581000000113931a9810000000ee3fbeb810000000c689c95e10000000771f877810000000da661c4810000000b2affafc10000000845ced041000000063459bca100000006344c0101000000027b519a010000000fb7ce9ac10000000c68aee56100000009ed600a810000000772071d8100000006345094e1000000027b5543810000000845ced041000000063459bca100000003b90ae1c1000000027b5c9681000000027b519a01000000000000000,0x1000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,63,31,47],⟨[0,1,2],[3,5]⟩⟩,[(25399,.vote 7 8),(12409,.vote 8 9),(4785,.both 6 7),(10529,.nested 7 8),(17938,.both 8 9),(3592,.late 3 7),(25348,.late 3 10)],0x10000001c7127d2010000001ab44f398100000019352cee0100000015d2e855a1000000167a21026100000013b93dc49100000013098506d100000010952067f10000000ff7b783910000000e4216ee510000000dab7894d10000000bb487c16100000009c12c9bb100000005da4781c10000000b0ab28a6100000008c77bf00100000006747187c100000004e0940e7100000004e0a1ca1100000001f3720d410000000b3bbcd1d100000009c111399100000006d769667100000005da3199a100000004e08f7a9100000001f363674100000004e098b77100000001f36acb2100000001f375c7a1000000000000000,0x800000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,31,63],⟨[0,1,2],[3,5]⟩⟩,[(25933,.vote 7 8),(12197,.vote 8 9),(8143,.both 6 7),(13029,.nested 7 8),(11939,.both 8 9),(8955,.late 3 9),(19803,.late 3 10)],0x10000001c5b7eee710000001aa17284310000001924b90c7100000015c92c9441000000167dae63a100000013ce54100100000012ba4d8c91000000109bce39110000000fef830c010000000e53282dd10000000d66904f710000000bb94a384100000009c509fdc100000005dca352a10000000b1ba6324100000008cae43db100000006823e381100000004e2805cf100000004e27bc91100000001f4318ee100000009c520c50100000005dcb58ba100000004e28e189100000001f44034e100000004e28040d100000001f43521e100000001f4317861000000000000000,0x800000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,31,79],⟨[0,1,2],[3,5]⟩⟩,[(28239,.vote 5 6),(20810,.vote 7 8),(163,.successor 6),(10408,.nested 7 8),(4441,.both 8 9),(18651,.late 3 9),(17287,.late 3 10)],0x10000002262a5a4e1000000203a3b82210000001e5e73dee10000001a52832ba10000001a7313a55100000016c7540fa100000015e7fd9ce1000000126ab01951000000153b7d7ec1000000126acbb4d100000011a74d93c10000000e8a35435100000009b1682cb100000007451543110000000d15cfdb5100000009b15f16c100000009b16904f100000007450db0c1000000045c95505100000002e86794a10000000db8ce2d910000000ba1cfd4910000000afa3f25f100000008b95ca14100000002e8763aa1000000045ca8420100000002e8702c01000000000000000,0x320000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,31,95],⟨[0,1,2],[3,5]⟩⟩,[(39063,.vote 7 8),(12919,.vote 8 9),(10671,.nested 7 8),(24009,.late 3 9),(13338,.late 3 10)],0x100000023f977e6c100000021bb6544a10000001fccf64dc10000001b93bc2ce10000001bb9e5c48100000017d9b75ac1000000174110fc410000001360e292810000001a1621bee1000000165c1cecc100000015c3768e4100000011e34824810000000a6f39020100000008f19e94010000000ceb5231c100000009f01602c100000009f019ac41000000077411e1a10000000478cf4a0100000002fb34dc010000000bece3eac100000008f1a9908100000002fb34dc010000000478dfc4c100000002fb3fd881000000000000000,0x4400000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,31,111],⟨[0,1,2],[3,5]⟩⟩,[(37753,.vote 7 8),(12564,.vote 8 9),(260,.successor 6),(9584,.nested 7 8),(7076,.both 8 9),(13967,.late 3 9),(18796,.late 3 10)],0x10000001ff63b60810000001dfe9f0d610000001c4cdfff81000000189f8801a100000018ba5e7041000000156be1688100000014c5054e010000001167a7ae41000000172399374100000013f7629981000000136e48f1810000001010eab081000000095f3439c1000000080875f9810000000bc241e1c100000008ed01c701000000094180bde100000006b1c247210000000404410d4100000002ad818a810000000a0f038cc1000000080866110100000002ad72e48100000002ad804801000000000000000,0x22000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,31,127],⟨[0,1,2],[3,5]⟩⟩,[(38352,.vote 7 8),(12313,.vote 8 9),(235,.successor 6),(9650,.nested 7 8),(6381,.both 8 9),(14862,.late 3 9),(18209,.late 3 10)],0x100000020382256210000001e3bca03810000001c85f7192100000018cf05524100000018eacb51d10000001591ca08e100000014ece882c1000000118674d7d1000000174d70ed81000000141da806210000001378c68001000000102d304ca1000000096fca75b100000008169483610000000bd79f7eb100000008fcc0f4410000000954e3d31100000006bd84da21000000040b58da9100000002b231812100000008169bc94100000002b231812100000002b238c701000000000000000,0x11000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,31,191],⟨[0,1,2],[3,5]⟩⟩,[(9412,.vote 6 7),(43582,.vote 7 8),(18244,.vote 8 9),(5647,.wait 6 7 6),(5647,.wait 8 9 8),(17469,.late 3 10)],0x100000013e854259100000012dbce9bb100000011f4895e91000000100fe625b100000010c83157e10000000ef2b5ad210000000eb61774a10000000d915335010000000c0a017b710000000ace81e6a10000000ab032ca61000000096d1f6e810000000a0ebba9a100000006aa5a7e410000000627010141000000057655f44100000003643c110100000002b391040100000005075dd4d100000002a475d40100000003739517a100000001616ed64100000001616ed641000000000000000,0x4000000000000000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,31,255],⟨[0,1,2],[3,5]⟩⟩,[(5381,.vote 6 7),(53763,.vote 7 8),(18287,.vote 8 9),(7295,.wait 8 9 8),(15274,.late 3 10)],0x100000011f8e24411000000110e1a2e510000001043e426110000000e7fbae3c10000000eb75913a10000000d15eeb5c10000000ce840a0210000000b9a56a7210000000c4b09b6710000000ab36938a10000000a8c41b86100000008ead75a81000000063dfb8f410000000559b39e41000000050f5b5401000000047567b50100000003911fc40100000002acd7d30100000002acd7d30100000001c88fe20100000001c893da41000000000000000,0x880000000000000000800000000000000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,31,287],⟨[0,1,2],[3,5]⟩⟩,[(9028,.gap 6 8),(40637,.nested 7 8),(13594,.successor 8),(36741,.late 3 10)],0x100000021f72815410000001fc26618610000001ddbfcf641000000194f8e2ca10000001aa3592c81000000192fc40d4100000013e0980dc1000000126d02ee81000000131b7570a100000013fdf65d410000000eaeca5dc10000000e3d804a8100000004e780b10100000002bc94250100000022a13875c100000019b44c94610000001c93762dc100000014a8d5586100000008fd55d881000000052c7b6201000000161357c6410000000f63c1e1810000001107e08a410000000b5a95b1810000000204961801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,31,319],⟨[0,1,2],[3,5]⟩⟩,[(14775,.nested 7 8),(7388,.successor 8),(29640,.late 3 7),(11171,.late 3 8),(37027,.late 3 10)],0x10000004376d96ed10000003eca6057910000003ac3e2e4d10000003210ec5ad100000034bb49df010000002d45607e410000002a61971e01000000247008612100000020aaff46d10000001d2661c0410000001a3b39e6810000001615525dc1000000161557dc0100000009effe350100000026ebefe6010000001dcff520c1000000172fecdce1000000108ff254a1000000108ff6e881000000069ff50a01000000109004a42100000006a000068100000006a003b001000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,63,31,351],⟨[0,1,2],[3,5]⟩⟩,[(9619,.nested 7 8),(4809,.successor 8),(34370,.late 3 8),(51202,.late 3 10)],0x10000004f76925d410000004a533787c100000045e65651410000003c33b46c610000003c9ae5f70100000033d90d0041000000323c46d5c1000000297a6ddf01000000356c7377d10000002cef686fc10000002b529b8e810000002290c297c100000014bd2f9c810000000f8de2cb010000002cef7bf7c10000002290d3aec10000002290d7584100000019eca022a10000000f8df171010000000a5ea0f6010000000f8e01ebc10000000a5eabf281000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,31,383],⟨[0,1,2],[3,5]⟩⟩,[(8723,.nested 7 8),(4362,.successor 8),(35825,.late 3 8),(51090,.late 3 10)],0x100000050639913410000004b2b99752100000046acf09a410000003cd7155fe10000003d34ada401000000343935b34100000032c2d4a2c100000029c75cb20100000036674fb1710000002df4e134410000002bcc42228100000022d0ca31c100000014e3aaaf810000000faac0ee010000002df4ccb24100000022d0b91ac1000000248e5de1e10000001a1c8c33a10000000faab248010000000a71cc30010000000a71d72c81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,31,447],⟨[0,1,2],[3,5]⟩⟩,[(20866,.gap 6 8),(18701,.late 3 7),(60433,.late 3 10)],0x1000000421adbf4010000003d5a7706c10000003942d13a01000000306ac68001000000354e314b010000002c762691010000002b4ba8fe0100000026dfa3a1010000001ebab10c010000001ac6111d01000000199b938a01000000152f8e2d010000002096c7f4010000000f990b3d010000002f8ed533c10000002607bca2010000001b04020c0100000014430189010000001bf08eb0010000000d8201060100000008d80aba01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,31,511],⟨[0,1,2],[3,5]⟩⟩,[(3622,.vote 7 8),(11412,.nested 7 8),(42483,.late 3 10),(42483,.late 5 10)],0x10000005556478fb10000005556478fb10000004e646715d100000044a703b6010000004567b246010000003c3a6cb3010000003a2ddde521000000310acc52010000003aea152f01000000324eb1cd0100000030905c5381000000276316c08100000022cb56520100000019efb0be010000003552f11d0100000029f7e63b810000002ac3f639010000001facf0ac010000001c7cb0b60100000012fdcb2401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,47],⟨[0,1,2],[3,5]⟩⟩,[(38090,.vote 4 5),(12703,.vote 6 7),(32752,.vote 7 8),(20,.wait 6 7 6),(33,.nested 7 8),(16402,.late 3 9)],0x10000001251296cc100000011550a9801000000107be596c10000000ea6995e810000000e3e20d4010000000c68eabb810000000c6977b9410000000afd9bd4010000000cd05774c10000000926f4c0c100000009276d9a4100000007527fd38100000003ab252c0100000003a8a4460100000000044aa5c10000000003af02010000000001d2eb4100000000013747810000000001407301000000000000000,0x420800080000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,3],⟨[0,1,2],[5]⟩⟩,[(4255,.vote 8 9),(4772,.gap 6 8),(28255,.nested 7 8),(31197,.nested 8 9),(31521,.late 5 10)],0x10000001c71f789c10000001c9835b1a100000019f1866861000000158c904ba1000000158c904ba100000011279a2ee100000011279a2ee10000000d8cbc856100000011b67895c10000000dda09a5010000000dda09a5010000000ac7b32781000000032e9f6561000000017aa45f810000000a3eaf7881000000080a08b081000000013622880100000000128a18010000001c0c0005c10000001994d3f061000000153922dfa1000000153922dfa100000010dd71cee100000010dd71cee10000000d4bd93161000000116c5035c10000000d992651010000000d992651010000000a9014df8100000003004629610000000155902f810000000a0711308100000007e4f4808100000001110e5801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,5],⟨[0,1,2],[3]⟩⟩,[(4994,.gap 6 8),(28814,.nested 7 8),(32809,.nested 8 9),(33383,.late 3 10)],0x10000001e95dd7ee10000001e6a0f94c10000001bc5702ca1000000171facb4e1000000171facb4e10000001279e93d210000001279e93d210000000ea23dc7e100000013077e0d010000000ef09bbb410000000ef09bbb410000000ba7d16c0100000003ba86d36100000001dddcc3810000000aaafd4d01000000084ea08101000000015f72b4010000000020d834010000001db56a76c10000001b213728a1000000168bdfcae1000000168bdfcae100000011f6886d2100000011f6886d210000000e2f4911e100000012841d3d010000000e7da705410000000e7da705410000000b4548d00100000003686a5161000000019c2c5b810000000a4874b101000000080cf01901000000011dc24c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,7],⟨[0,1,2],[3,5]⟩⟩,[(5341,.gap 6 8),(28119,.nested 7 8),(32392,.nested 8 9),(34148,.late 3 10)],0x10000001fbdcc77c10000001db0e616410000001cd48091c1000000181bd59fc1000000181bd59fc100000013632aadc100000013632aadc10000000f739f290100000013a3c86d410000000f83ec22410000000f83ec22410000000c2d2f448100000004700a6a81000000025b37d4010000000b6be4d88100000008a42f948100000001fa929e0100000000647aa8010000001ade1b49c10000001657adabc10000001657adabc100000011d1400dc100000011d1400dc10000000e13f1dd010000001211ddcd410000000e243ed6410000000e243ed6410000000affbf4c810000000374d7c68100000001924284010000000a3e74e08100000007db3a448100000001319d4e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,15],⟨[0,1,2],[3,5]⟩⟩,[(1495,.vote 7 8),(25760,.vote 7 9),(10246,.nested 7 8),(18442,.nested 8 9),(12807,.late 3 7),(31250,.late 3 10)],0x100000028adfa38110000002608c357b100000023c17f1d110000001f56d43d010000001eda4035a10000001a71ad6a210000001a71ad6a2100000015b87f8c81000000164b152f0100000012491b098100000012491b09810000000e9069e0810000000ce1be698100000007281780c10000000e504a78c100000008969c3d01000000072820a88100000002dce1300100000013e34f7d01000000106c994221000000106c9942210000000d21dbfc810000000c4601070100000009b277798100000009b2777981000000076836e881000000072805314100000002dccb370100000007281780c100000002dcd9dd0100000002dcd28a01000000000000000,0x1000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,63,63,23],⟨[0,1,2],[3,5]⟩⟩,[(16704,.vote 7 8),(18351,.vote 8 9),(2548,.both 6 7),(10371,.nested 7 8),(16779,.nested 8 9),(7867,.late 3 7),(27381,.late 3 10)],0x1000000228a170511000000206c4813110000001e99a2f5110000001a4c8c3d410000001c2683044100000017c3675a4100000016ab5fbb010000001424bc9f21000000133976eb610000001127017ec10000001036faf6410000000e380d70010000000bd9547ec1000000071bff30810000000aaa0b004100000005ecb3a8c100000005eca5ed21000000025ea6bc01000000117c94b6410000000e48cc6a410000000bd9750d2100000008dbb9ecc1000000071c193c0100000005ecb3a8c1000000025eb1b88100000005ecb8bfe1000000025eb5cb01000000025eaace81000000000000000,0x4000,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,31],⟨[0,1,2],[3,5]⟩⟩,[(16380,.vote 7 8),(17668,.vote 8 9),(4858,.both 6 7),(11621,.nested 7 8),(17318,.nested 8 9),(4811,.late 3 7),(27344,.late 3 10)],0x10000001fe68efef10000001df84b2fd10000001c4e98bdf100000018813cd8d1000000196044c041000000164e63e8e1000000152d5d6e61000000130c69608100000011dd8fc2a1000000101408af610000000f1c4c46610000000d722bfdc10000000b34807b1100000006b91b07010000000a158fd801000000059a2e81b1000000059a3c3d51000000023db13c010000000d579ef8e10000000b347d0e81000000083c1c5d6100000006b91849c1000000059a456511000000023db88f01000000059a2fa901000000023da72bc1000000023db22841000000000000000,0x10000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,47],⟨[0,1,2],[3,5]⟩⟩,[(15391,.vote 7 8),(15962,.vote 8 9),(8634,.both 6 7),(13814,.nested 7 8),(18466,.nested 8 9),(27734,.late 3 10)],0x10000001c37fc92510000001a8dada811000000191e82b0510000001609339421000000162a569741000000132304a661000000145733e9e1000000119bd5b3610000000ffbe34ee10000000d97649a210000000e9f8d1d210000000c6dfa69410000000a5bacb7910000000636fc7b0100000009527f1241000000052dce1c11000000052dd743d1000000021251b8010000000c0ded09e10000000a5bb7af61000000075f6f19210000000637054141000000052de06b910000000212590b01000000052dd913e10000000212532b4100000002125a7e41000000000000000,0x80000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,63],⟨[0,1,2],[3,5]⟩⟩,[(10266,.vote 4 5),(24647,.vote 7 8),(13162,.vote 8 9),(6531,.both 6 7),(10449,.nested 7 8),(13968,.nested 8 9),(20978,.late 3 10)],0x100000015d4bb35710000001492458cb1000000137c8bbf7100000011153dae4100000010c40d58210000000e7999b7910000000e7999b7910000000d51b7b3910000000d8270ed310000000a47c6f3310000000a47c6f3310000000966d2a86100000007d5b8e09100000004b3674a01000000070d21ade100000003eacef77100000003eadcb31100000001911d8c0100000007d5d0499100000004b37a046100000003eaef029100000001912c320100000003eae1cc91000000019121a06100000001912c9ce1000000000000000,0x340000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,79],⟨[0,1,2],[3,5]⟩⟩,[(52300,.vote 4 5),(9505,.vote 7 8),(4541,.vote 8 9),(320,.successor 6),(5683,.nested 7 8),(8719,.both 8 9),(3427,.late 3 9),(15503,.late 3 10)],0x10000001401ab90c100000012deb0e80100000011e4141ac10000000fc0fee9110000000e5267a1010000000c3df7eb010000000c3df7eb010000000a52344a710000000d78670ec10000000b0a9d1c410000000b0a9d1c4100000009763fa201000000058ebeb39100000004bb29daf1000000054afdc60100000003f8472c110000000261c3f33100000001968ae661000000089af7a3d100000005e3f7b7d100000005e3f7b7d100000004c373574100000001967c406100000001967ad681000000000000000,0xa001400000000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,95],⟨[0,1,2],[3,5]⟩⟩,[(43079,.vote 4 5),(3607,.vote 6 7),(16288,.vote 7 8),(18582,.vote 8 9),(1744,.nested 7 8),(3655,.both 8 9),(13045,.late 3 10)],0x100000010a30b9ce10000000fda86c6010000000f2dd32de10000000db89abee10000000c93dbf2a10000000b1ea383a10000000b1c13a61100000009e9a8a7010000000c43624fe10000000958f171e1000000094992408100000007f0325ee100000005c3a8061100000004ce10662100000004657cd2b10000000322273561000000032da2d6b10000000228ac056100000001ca975f1100000001762e4ec1000000007cb85b61000000007cbd9801000000000000000,0xa4000001480000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,111],⟨[0,1,2],[3,5]⟩⟩,[(37780,.vote 4 5),(11009,.vote 7 8),(3375,.vote 8 9),(14772,.both 4 5),(7347,.nested 7 8),(16532,.late 3 9),(9184,.late 3 10)],0x1000000169737ba61000000150bedc2e100000013d68a54a100000012fa9eb7610000000dd8eeb0210000000cbee2a66100000013596816610000000d22d41821000000113d28a1610000000b016c906100000011ca12c2410000000b655e0221000000072f5a060100000005b2b14b0100000006d7b001c10000000521c38c21000000031444e001000000020d8340010000000b5875c0c10000000628a36281000000020d91e601000000020d7f9681000000000000000,0x4805000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,127],⟨[0,1,2],[3,5]⟩⟩,[(52079,.vote 4 5),(10547,.vote 7 8),(6598,.vote 8 9),(4629,.nested 7 8),(9703,.both 8 9),(16444,.late 3 10)],0x10000001236a2c1810000001139dea70100000010602b4d810000000e89b3d9810000000cb33c65810000000adcc4f1810000000adcc4f181000000093bd0dbf10000000e1a74f5410000000a6d860d410000000a6d860d4100000008e0f962610000000523db371100000004a034e82100000004cf008d8100000003b30757110000000256fd17b100000001aa87f36100000003e1618841000000014b250161000000014b178581000000000000000,0x24044000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,63,63,191,3],⟨[0,1,2],[5]⟩⟩,[(1550,.vote 8 10),(9557,.wait 6 7 6),(7270,.wait 8 9 8),(40524,.nested 9 10),(41100,.late 5 11)],0x10000002c5cb070010000002c90c00681000000291ab84b81000000236052cb41000000239ce576b10000001dfcd02f110000001dfcd02f11000000183cf1eff10000001a8ae4760100000015e296f80100000015e296f801000000114dcc0d4100000013677c19510000000da3698b0100000012b3a478e10000000cbb4e53010000000ec1b0478100000009f46d76010000000576da30110000000208ee4a81000000029811a8c10000000020f580010000002b96ef70010000002865720b8100000022bb874b4100000022f819f6b10000001d687f6f110000001d687f6f1100000017b91beff100000019f693b601000000155ec0f801000000155ec0f80100000010da70cd4100000012f420d9510000000d40890b0100000012404938e10000000c68e893010000000e5ecfc78100000009b2827601000000052474701100000001c7034a81000000025626a8c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,191,5],⟨[0,1,2],[3]⟩⟩,[(7836,.wait 6 7 6),(6003,.wait 8 9 8),(42752,.nested 9 10),(43408,.late 3 11)],0x10000002dd45e1b910000002d9cb395910000002a2c3dab91000000243c94a191000000241285c8910000001e1bda45110000001e1bda4511000000180b3c0a310000001c9cbe388100000017713bdc8100000017713bdc810000001255d5a22100000012ba9620110000000dfa67b8810000001374a48f810000000e85032d010000000edfda10010000000ae570ae01000000049887fbd100000001c2c99541000000023582c10100000000258960010000002cbb7b5591000000295dca1b910000002380e5c1910000002356d6e8910000001d72f015110000001d72f015110000001775168a310000001bf3d4088100000016db165c8100000016db165c8100000011d274d22100000012373550110000000d89cb988100000012f143bf810000000e272bbd010000000e6f3df0010000000a9a5dee01000000043ab08bd10000000177b6d54100000001ea700101000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,191,7],⟨[0,1,2],[3,5]⟩⟩,[(7826,.wait 6 7 6),(5585,.wait 8 9 8),(42423,.nested 9 10),(44165,.late 3 11)],0x10000002ed772c6510000002c3092e9710000002b174f7c9100000025144f455100000024ea4e29d10000001ee04dc3510000001ee04dc35100000018bb4937310000001d5e49f2c1000000181f305481000000181f30548100000012ef13ac2100000013583215510000000e80e46e01000000144db982810000000f21847bc10000000f996919810000000b621bf68100000005126679910000000224e899c100000002b12aef810000000063ad940100000028f314ce910000002321eb615100000022f7ea45d10000001d1fc0a9510000001d1fc0a951000000172c92e7310000001b9dbcd8c100000016907a048100000016907a0481000000119234262100000011fb528f510000000d55dbb20100000012f0d9fc810000000e285289c10000000e6e605d810000000a9ac0ce810000000419348791000000015d8d71c100000001e9cfc781000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,191,15],⟨[0,1,2],[3,5]⟩⟩,[(7590,.wait 6 7 6),(6798,.wait 8 9 8),(41686,.nested 9 10),(43926,.late 3 11)],0x10000002d90c9e0010000002aed967dc100000028a80e3e01000000256807a10100000022eaf819810000001f40c43b410000001f40c43b41000000192bbf23c10000001dc82be981000000188e6dc101000000188e6dc1010000001366ede6c100000013cb6441c10000000ef418420100000013e2da5fc10000000ebf13ad810000000f573bd6010000000b20fa610100000005a61335c100000002a9d1b08100000002db637a8100000000802c800100000022e72921010000001cfffbfb410000001cfffbfb41000000172b0d23c10000001b8763a981000000168dbbc101000000168dbbc10100000011a65226c1000000120ac881c10000000d7392c20100000012223e9fc10000000d7ea46d810000000dd6b656010000000a20a161010000000465a3f5c100000001a978b08100000001db0a7a81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,191,23],⟨[0,1,2],[3,5]⟩⟩,[(4507,.vote 9 10),(15045,.both 6 7),(24073,.nested 9 10),(16151,.late 3 9),(40224,.late 3 11)],0x10000003759ec10a100000033f75d2301000000310d053ba10000002a9f2453110000002bd7fe229100000025a31e84a100000024ed6c69510000001ff32dc1d10000001f626995710000001b732dd7d10000001abf62c30100000016ecbef4d10000001f7a7de2d100000015acacd0c100000016ecbb6e710000000f1e4ce19100000015aca895f10000000dacec4461000000103ebce23100000009066b4901000000090667c2a1000000039c2aea010000001efbb007b100000019f052da010000001569e4ab71000000117954ae410000000e1c685f9100000014eb3d34710000000ceb80e2e10000000e1c6424c100000006f9254d610000000ceb7d5c8100000006b9d5cb81000000090667c2a1000000039c2aea01000000039c281821000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,63,63,191,31],⟨[0,1,2],[3,5]⟩⟩,[(4778,.vote 9 10),(15003,.both 6 7),(24004,.nested 9 10),(16105,.late 3 9),(40110,.late 3 11)],0x1000000373eb677a100000033de9d260100000030f66382a10000002a9859f0d10000002b1d072ce1000000259ff16bd100000024eaca5c910000001ff42a33710000001f63bb01910000001b775d1d710000001ac41a8a4100000016f4420a310000001f6fdb9fc100000015a917750100000016f44f3b810000000f237e923100000015a92749d10000000daf2a4d8100000010330eb0d100000008ffe9068100000008fff637d1000000039997bc0100000019dd3d9f41000000155a239201000000116c7045410000000e12025d3100000014dc04a3d10000000ce20b51010000000e1212320100000006f3f82ce10000000ce218825100000006b4e65e0100000008ffe3e8510000000399891601000000039993a3e1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,191,47],⟨[0,1,2],[3,5]⟩⟩,[(5107,.vote 9 10),(14951,.both 6 7),(23921,.nested 9 10),(16050,.late 3 9),(39971,.late 3 11)],0x1000000371bdef9e100000033bec10f0100000030d918eae10000002a906072710000002b0b282fc100000024e7d2b371000000259c5be6310000001ff593aa710000001f65ad9cd10000001aca2002810000001b7cc5e67100000016fda393f10000001f62e2138100000015a4c754c100000016fda1b8210000000f29d889b100000015a4c519d10000000db1dbb1e10000001024bd2b1100000008f7f88e0100000008f7f6b2310000000396636c0100000019c66d508100000015474b5d21000000115d1b01c10000000e059ef7b100000014c999ec510000000cd6b084610000000e059cbcc100000006edd23ea10000000cd6aea89100000006aef6978100000008f7f6b2310000000396636c01000000039661ef61000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,191,63],⟨[0,1,2],[3,5]⟩⟩,[(9164,.vote 9 10),(14967,.both 6 7),(6933,.successor 7),(18400,.nested 9 10),(16067,.late 3 9),(34468,.late 3 11)],0x100000033a6a35a01000000309dd92a610000002e00d1f501000000284a24b55100000028e24c8c11000000235bf456c1000000235bf456c10000001fcd5fec310000001cefe4965100000018f648c65100000018f648c65100000016661c5d010000001aace95f6100000011b27cb00100000016661e45e10000000e04edebf100000011b27e53110000000a83c022810000001029379d1100000008fa796c8100000008fa7ac9b100000003976b180100000013c05beba10000000bf879aaf1000000102921a41100000008fa671d010000000bf87b4e010000000562fd1c6100000008fa687a3100000003975c720100000008fa687a3100000003975c720100000003975d8961000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,191,79],⟨[0,1,2],[3,5]⟩⟩,[(44368,.vote 4 5),(14235,.vote 6 7),(19541,.vote 9 10),(7285,.late 3 9),(7285,.late 3 10),(7285,.late 3 11)],0x100000018f7b74c0100000017a7c697610000001686707f01000000141529b20100000012744fd401000000100309070100000010030907010000000d6f05678100000011a3e2e5010000000cc1554b010000000cc1554b010000000a500e7e0100000008f4ae4501000000082441560100000009c51b3401000000068367780100000005b2fa890100000004e28d9a01000000056d80e401000000041220ab01000000027146cd0100000001a0d9de010000000a500e7e01000000070e5ac201000000070e5ac201000000056d80e401000000041220ab01000000027146cd0100000001a0d9de0100000001a0d9de01000000000000000,0x38000000000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,191,95],⟨[0,1,2],[3,5]⟩⟩,[(43202,.vote 6 7),(35926,.vote 9 10),(5985,.late 3 9),(5985,.late 3 10),(8903,.late 3 11)],0x10000001720d9bfa100000015e001454100000014cbab54a1000000127a612c41000000126c1c38010000001016edcd010000001016edcd010000000da53579810000000f183648010000000cc307dd010000000cc307dd010000000a6dd972010000000950765d010000000851bed8010000000a4f2de20100000006fb47f20100000006500c7f01000000055154fa0100000005a7a896010000000428df6c0100000002fc268f0100000001fd6f0a0100000005cc033a0100000004758c54010000000358293f010000000201b25901000000015676e601000000015676e601000000000000000,0x8081020c00000100000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,191,111],⟨[0,1,2],[3,5]⟩⟩,[(49752,.vote 4 5),(11752,.vote 6 7),(13149,.vote 9 10),(8449,.late 3 9),(8449,.late 3 10),(8449,.late 3 11)],0x10000001cf4fc9c010000001b6f5eade10000001a1fcda301000000174a9eaa0100000015672a04010000001291fb0b010000001291fb0b010000000f9482598100000014756fb1010000000ecb11bf010000000ecb11bf010000000bf5e2c6010000000a630191010000000971473e010000000b54bbe401000000078dd29801000000069c18450100000005aa5df201000000064b84d40100000004b8a39f0100000002d52ef90100000001e374a601000000082ef97a01000000064b84d40100000004b8a39f0100000002d52ef90100000001e374a60100000001e374a601000000000000000,0x20000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,63,63,191,127],⟨[0,1,2],[3,5]⟩⟩,[(17391,.vote 4 5),(40490,.vote 6 7),(21300,.vote 9 10),(6940,.late 3 9),(6940,.late 3 10),(6940,.late 3 11)],0x100000017c90510010000001688fd248100000015755ad4010000001321b0980100000011949470010000000f40ea34010000000f40ea34010000000ccc284a0100000010ce065c010000000c26b1e4010000000c26b1e40100000009d307a80100000008881adc0100000007c18cc801000000094ea8f001000000063470a001000000056de28c0100000004a7547801000000052bb3300100000003e0c664010000000253aa3c01000000018d1c2801000000052bb3300100000003e0c664010000000253aa3c01000000018d1c2801000000018d1c2801000000000000000,0x1060400000000000000000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,191,191],⟨[0,1,2],[3,5]⟩⟩,[(8586,.vote 6 7),(5473,.vote 9 10),(22739,.both 6 7),(21067,.late 3 9),(21067,.late 3 10),(21067,.late 3 11)],0x10000003ac142e74100000036f5c743e100000033b110f4410000002c8a04fbd10000002d5d51f651000000267cf119c1000000267cf119c100000020756c35c10000001ef6d1fcd10000001a713172d10000001a713172d1000000161b61ff41000000232fe7bd01000000161b76058100000016dab05c210000000cb07ebe61000000173a6b90d10000000cb088c181000000164f8b64510000000bc5a895010000000cb4ca891100000004b576a201000000164f8b64510000000bc5a895010000000cb4ca891100000004b576a2010000000cb4ca891100000004b576a2010000000574c4fee1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,191,255],⟨[0,1,2],[3,5]⟩⟩,[(50648,.vote 6 7),(15420,.vote 9 10),(11311,.late 3 9),(11311,.late 3 10),(11311,.late 3 11)],0x100000024507106e10000002246d8af0100000020859c4fe10000001cc2226bc10000001ca72abc0100000018dc56050100000018dc56050100000014db91ee810000001798b9c80100000013cde5110100000013cde511010000001003105a010000000de7b69f010000000ca41a62010000000f2b52dc010000000a1ce1e80100000008d945ab010000000795a96e01000000086d66ec0100000006520d310100000003cad4b7010000000287387a0100000006520d31010000000287387a010000000287387a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,191,319],⟨[0,1,2],[3,5]⟩⟩,[(2258,.vote 6 7),(24435,.gap 6 8),(12218,.successor 8),(24435,.late 3 10),(36653,.late 3 11)],0x100000039cd92b601000000362291da0100000032f9d4d6010000002c2616f6010000002ee12e3f01000000280d705f01000000280d705f0100000025524f52010000001e7e9b36010000001a65f49f010000001a65f49f0100000017aadd56010000001e0a24c2010000001234ac53010000001e0a00230100000012349b3c010000001893d191010000000da7746d010000001234ac530100000008315481010000000da7746d0100000005762e920100000012b5cf6801000000083145db010000000da7746d0100000005762e920100000005762e9201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,191,383],⟨[0,1,2],[3,5]⟩⟩,[(12367,.vote 6 7),(34466,.vote 7 8),(26584,.late 3 10),(26584,.late 3 11)],0x10000003996d8e021000000366595ae2100000033a5b2d0210000002da11666010000002dbd82470100000027cc5c370100000027cc5c370100000021db362701000000269f77680100000020ae51580100000020ae5158010000001abd2b480100000017c498400100000013ce7ee0010000001abd2b480100000013ce7ee00100000013ce7ee0010000000edadf28010000000be24c200100000008e9b9180100000008e9b9180100000005f126100100000008e9b9180100000005f1261001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,191,447],⟨[0,1,2],[3,5]⟩⟩,[(54035,.vote 6 7),(129,.wait 6 7 6),(27139,.late 3 10),(18698,.late 3 11)],0x100000034511bfce1000000319088b5010000002f31b3c5e10000002a12a42ec10000002a15fc61e100000024f6eccac100000024f6eccac10000001fdb3566c10000001fd32281010000001ab76b1d010000001ab76b1d01000000159bb3b901000000109fef4c210000001083ad28010000001c260cc84100000011e68b1a810000000ce2b3c7e10000000cce84898100000006590bf8610000000644dcba01000000043e0e4781000000042de87c0100000006210dbd810000000610e7f201000000000812e5c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,191,511],⟨[0,1,2],[3,5]⟩⟩,[(49067,.vote 6 7),(25467,.late 3 10),(25467,.late 3 11)],0x10000003b333a480100000038244e01c10000003581fe86010000002fd0c2c4010000002fd0c2c4010000002a1f8702010000002a1f870201000000246e4b4001000000246e4b40010000001ebd0f7e010000001ebd0f7e01000000190bd3bc0100000016c4ef080100000012f971dc010000001f4ec8ab0100000013ec51270100000012f971dc010000000e3b1565010000000b627784010000000889d9a3010000000889d9a30100000005b13bc20100000005b13bc201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,191,703],⟨[0,1,2],[3,5]⟩⟩,[(5435,.height 6),(20546,.both 6 7),(9518,.successor 7),(27491,.late 3 9),(37009,.late 3 11)],0x10000004192055b510000003db29213d100000039c12a1e5100000031bf939ea100000032e578fce10000002b3fd247810000002b3fd2478100000025eea04831000000223c1182e10000001d5288cce10000001d5288cce100000019a484888100000022dc15631100000015e693340100000019a48673c10000000d5a6a394100000015e69614e10000000a47e235010000001ed7a97fe10000001205664601000000120568ac110000000845ac06010000000f5ca0e31100000006250c320100000006250e1d41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,191,767],⟨[0,1,2],[3,5]⟩⟩,[(22991,.wait 8 9 8),(14435,.late 3 9),(62574,.late 3 11)],0x10000004d6c99e52100000048ccdef7c100000044d15b22210000003c361c5f210000003c361c5f21000000339add9c21000000339add9c210000002b3d51ef4100000036ee5f73210000002e5320b0210000002e5320b02100000025f5950341000000273e7891c100000020eadb6561000000198b6e3d010000001443b15101000000158c94df810000000fd736c40100000026e9abfe610000001c8ace675100000014fac4fe010000000dfc83540100000008d8ee9841000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,63,63,191,959],⟨[0,1,2],[3,5]⟩⟩,[(25382,.height 6),(15914,.wait 6 7 6),(58704,.late 3 11)],0x10000004bf959b0c10000004872fe02c10000004293a16ec100000039589e47810000003dcb661cc1000000349062f581000000349062f5810000002fc827a3810000002637c38e01000000216f883c01000000216f883c010000001ca74cea010000002fe67999a10000001a3e23c00100000029d0633d8100000016af8884010000002666e1904100000013ae9ad0010000002666e1904100000013ae9ad0010000001c5b5372e10000000d1f11e0010000000990641581000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,191,1023],⟨[0,1,2],[3,5]⟩⟩,[(989,.height 6),(49505,.late 3 11),(49505,.late 5 11)],0x10000006c6a1ce4510000006c6a1ce4510000006436136ab10000005904eb9f8100000059131173010000004de612e6010000004de612e60100000042c73a2c810000004d74e44a010000004264316401000000426431640100000037537e7e0100000037a86173010000002c42cb980100000037a86173010000002c42cb98010000002c8988b981000000213218b2010000002c8988b981000000213218b201000000216ab00001000000162165cc01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,255,3],⟨[0,1,2],[5]⟩⟩,[(2016,.vote 8 10),(8223,.wait 8 9 8),(44484,.nested 9 10),(45277,.late 5 11)],0x1000000324a17cff10000003285b62fd10000002eb4802bd10000002865f0189100000028699da541000000221c0e5b41000000221c0e5b410000001bebeb76c1000000220d5828810000001bbfc8de810000001bbfc8de8100000015884ae0a100000015884ae0a10000000f24aa4a8100000015b6912a01000000105444ed01000000105444ed010000000af1f8b001000000025d691e41000000002d6036010000003139d68bf10000002dbaef02d100000027830f0a910000002786bc9741000000214fdd6841000000214fdd68410000001b366a9ec100000021412735810000001b0a4806810000001b0a48068100000014e97a23a100000014e97a23a10000000e9c89a881000000152e7088010000000fe2d466010000000fe2d466010000000a973844010000000202a8b241000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,255,5],⟨[0,1,2],[3]⟩⟩,[(7067,.wait 8 9 8),(46023,.nested 9 10),(46910,.late 3 11)],0x100000033f8081e2100000033b953c76100000030031ba561000000297af53a51000000297e1e69c100000022f6d4ae8100000022f6d4ae810000001c88d46ec100000022ea2ff0c10000001c62e635810000001c62e6358100000015ee9396e100000015ee9396e10000000f5452bf010000001727271301000000116a0d98c1000000116a0d98c10000000bacf41e81000000021fd10f410000000032c12a010000003288cccb610000002eebf53e61000000287d2f685100000028805897c100000022126f718100000022126f71810000001bbdcfc6c10000002205cab3c10000001b97e18d810000001b97e18d81000000153cef83e1000000153cef83e10000000ebc0f4101000000168ee3950100000010eb2aafc100000010eb2aafc10000000b4771ca8100000001ba4ebb41000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,255,7],⟨[0,1,2],[3,5]⟩⟩,[(6298,.wait 8 9 8),(45896,.nested 9 10),(47806,.late 3 11)],0x100000034ff597d91000000322082145100000030efe1f9910000002a4f199d610000002a51eabf8100000023b1e70f8100000023b1e70f810000001d286c708100000023a6a287010000001d069ed7010000001d069ed701000000167781f3c1000000167781f3c10000000fc6977701000000181c998c010000001230c5ca010000001230c5ca010000000c44f208010000000264c27d81000000006d4a84010000002e96c82391000000282ca50961000000282f762b8100000021c617bd8100000021c617bd810000001b7342608100000021bad335010000001b5174c7010000001b5174c70100000014f8fd25c100000014f8fd25c10000000e7eb7eb0100000016d4ba0001000000111f8b8001000000111f8b80010000000b6a5d0001000000018a2d7581000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,255,15],⟨[0,1,2],[3,5]⟩⟩,[(6339,.wait 8 9 8),(45899,.nested 9 10),(47762,.late 3 11)],0x100000033510b6fa10000003072e12ae10000002dfa9019a10000002a45235dd100000027b762094100000023a932478100000023a93247810000001d2119fcc1000000239ddaf7c10000001cff140d810000001cff140d810000001671501ae10000001671501ae10000000fc1863901000000181044cf010000001226da1dc10000001226da1dc10000000c3d6f6c810000000261f27541000000006a9a0a010000002830212bd100000021c97d1a8100000021c97d1a810000001b76b1d4c100000021be25cac10000001b54abe5810000001b54abe58100000014fc34f7e100000014fc34f7e10000000e81b81b0100000016d076b101000000111c5904c1000000111c5904c10000000b683b5881000000018cbe6141000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,255,23],⟨[0,1,2],[3,5]⟩⟩,[(7731,.wait 8 9 8),(44915,.nested 9 10),(47354,.late 3 11)],0x1000000321679f8710000002f3e9534b10000002ccbaaea7100000026dba2f6510000002a7ab569c100000023eea4898100000021010af4410000001d7e3d60c100000020bdab20210000001d54becd810000001ad23b290100000016dd6d36e100000016dd6d36e1000000103c9d0d01000000174714e7010000001198338fc10000001198338fc10000000be952388100000002fafcb941000000008b8f8a0100000027c0e7b7c1000000217a9e9c810000001b4fff38c10000001b2680a58100000014f4f6d3e100000014f4f6d3e10000000e99ee6f0100000015a4664901000000103b4cb6c1000000103b4cb6c10000000ad233248100000001e3dda541000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,255,31],⟨[0,1,2],[3,5]⟩⟩,[(7750,.wait 8 9 8),(44961,.nested 9 10),(47290,.late 3 11)],0x100000031a60cb1a10000002ecf23c5e10000002c5d1263a100000026c668147100000027e342c38100000023dbde824100000020ed8064810000001d6d09468100000020aa09d2e10000001d437098010000001ac0447e8100000016cdac948100000016cdac9481000000102e4fe28100000017389ad901000000118bc53041000000118bc530410000000bdeef878100000002ef967e81000000008544360100000021842b8f410000001b57f86e810000001b2e5fc00100000014fb3dd78100000014fb3dd7810000000e9e83408100000015a8ce3701000000103e9aa941000000103e9aa9410000000ad4671b8100000001e50e1281000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,63,63,255,47],⟨[0,1,2],[3,5]⟩⟩,[(9072,.wait 8 9 8),(43210,.nested 9 10),(47718,.late 3 11)],0x1000000328f1f8ef10000002fb1a26eb10000002d39e67cf1000000280a341a7100000027809b9701000000222b62850100000024fc878e810000001e92b4b50100000021e7a4d3c10000001bf7e3d2010000001e6203910100000017f013318100000017f0133181000000114d71ae01000000171ce1ae010000001196260c810000001196260c810000000c0f6a6b0100000004082ea7010000000101f3280100000020a744c7810000001abe6b82010000001a8dba5e01000000149cc39281000000149cc392810000000e7b1ba30100000014170836010000000f114628810000000f114628810000000a0b841b010000000237cbc401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,255,63],⟨[0,1,2],[3,5]⟩⟩,[(9140,.wait 8 9 8),(43267,.nested 9 10),(47593,.late 3 11)],0x100000031dfd5bc410000002f04447de10000002c8e303141000000272d5c2021000000276506b6c10000002213612bc10000002213612bc10000001e7f1055c10000002134b6d1410000001be31146410000001be311464100000017df6b430100000017df6b4301000000113fc6304100000016fe02d901000000117c646bc1000000117c646bc10000000bfac5fe8100000004007c0ac100000000f78924010000001acb8f4e0100000014a7aecd4100000014a7aecd410000000e83ce4c810000001417676d010000000f118d91c10000000f118d91c10000000a0bb3b681000000023c0d4b01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,255,79],⟨[0,1,2],[3,5]⟩⟩,[(28474,.vote 9 10),(15895,.nested 9 10),(19868,.late 3 9),(35763,.late 3 11)],0x10000003a32ce550100000036dbaf166100000033fb30b8010000002dde3a0b610000002d7fbb9fd100000027481e02d100000027481e02d10000002095c564910000002972c740c100000022c979068100000022c97906810000001c202acc410000001b16e4080100000016345583a100000015182437e100000011c37d1ac100000010e01be0410000000d529c74810000000b1a23e4010000000470db280100000017af5aa0c1000000133e79fa81000000133e79fa810000000ecd9954410000000b1a319fa100000006a95936c10000000470e624810000000470db2801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,255,95],⟨[0,1,2],[3,5]⟩⟩,[(34356,.vote 9 10),(14588,.nested 9 10),(18234,.late 3 9),(32822,.late 3 11)],0x1000000354972c9810000003238a66f810000002f94b9798100000029ebd92ab100000029c1d7c971000000240d1e797100000023f0a98a410000001de7c1f661000000250550a0810000001fed1a74010000001f1c6b9a0100000019d009b70100000018dc930e010000001460dc5b81000000135c0cc781000000104d8469010000000f7cd58f010000000c3a217a010000000a3065060100000004135b9c0100000011a959d2010000000d95f6e3010000000a30775581000000061d1f630100000004136a420100000004135b9c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,255,111],⟨[0,1,2],[3,5]⟩⟩,[(36035,.vote 9 10),(14214,.nested 9 10),(17768,.late 3 9),(31982,.late 3 11)],0x100000033e4af000100000030e7f5d5c10000002e55531e0100000028d954c3c10000002894ac11010000002305502f0100000023210a59b10000001d23ed0ef10000002412e378410000001e50b248010000001f1c07810100000019270102810000001839c8400100000013db6e084100000012dd3e02c10000000fe2bac3810000000f17658a810000000bea0cfd0100000009edbb980100000003f8b1700100000011359a79010000000d3cecb28100000009edb2704100000005f4ff2b8100000003f8aa1d0100000003f8b17001000000000000000,0x40000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,255,127],⟨[0,1,2],[3,5]⟩⟩,[(30273,.vote 9 10),(18128,.nested 9 10),(10811,.late 3 9),(34863,.late 3 11),(5924,.slope 8 9)],0x10000002f054246110000002c4730685100000029ea83e81100000024da6c670100000024b4a86f010000001f99ea11010000001f99ea11010000001a3d14c101000000204a2741010000001b2f68e3010000001b2f68e301000000169653e1010000001567c8b501000000110c46a381000000116fe1e8010000000ef66c61010000000df319a9010000000b38cf74010000000959f6010100000003bd959a010000000b5d93130100000007b250a281000000059c76600100000003bda4400100000003bd959a01000000000000000,0x1000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,255,191],⟨[0,1,2],[3,5]⟩⟩,[(39975,.vote 6 7),(8347,.vote 9 10),(6774,.wait 8 9 8),(15901,.nested 9 10),(26156,.late 3 11),(2846,.slope 8 9)],0x10000001c8a33fbe10000001af8269761000000199ddfb7e100000016b763065100000016a1f742c100000013b5a2fec100000013b5a2fec100000010b0a504e100000012b9ef16810000000fcd9ad2810000000fcd9ad2810000000cf3745fc10000000dfcd4c6810000000aaa890d010000000bfa05bbc10000000847d32bc1000000092b4a5f4100000006e0757d8100000005bb04a9a1000000024acbba01000000071c71988100000004ef8bbc0100000003704d0e41000000024ade0981000000024ad19a81000000000000000,0x40000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,255,255],⟨[0,1,2],[3,5]⟩⟩,[(64896,.vote 4 5),(11648,.vote 9 10),(7819,.late 3 9),(7819,.late 3 10),(7819,.late 3 11)],0x10000001a8872be51000000191fe212f100000017e9568b51000000154a3a585100000012ab1e2551000000100c01f251000000100c01f2510000000d537a034100000012eee81b010000000db0afb5010000000db0afb5010000000b119382010000000b1193820100000008bd08aa0100000008bd08aa0100000006fda0880100000006fda08801000000053e386601000000045e84550100000001bf682201000000045e84550100000001bf68220100000001bf682201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,255,319],⟨[0,1,2],[3,5]⟩⟩,[(18312,.vote 7 8),(12309,.vote 9 10),(34689,.late 3 10),(34689,.late 3 11)],0x100000049a8bea901000000457e502a4100000041e7d303010000003a26e75d010000003a26e75d010000003265fbb7010000003265fbb7010000002aa51011010000003265fbb7010000002aa51011010000002aa510110100000022e4246b0100000022e4246b010000001b2338c50100000023142a1e810000001c98ba72010000001c98ba720100000015728bd5810000000ba161790100000007c0eba6010000000f81d74c010000000ba16179010000000ba161790100000007c0eba601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,255,383],⟨[0,1,2],[3,5]⟩⟩,[(28711,.vote 7 8),(35645,.late 3 10),(35645,.late 3 11)],0x10000004bb06bc501000000476899714100000043b8cc37010000003bc12ca9010000003bc12ca90100000033c98d1b0100000033c98d1b010000002bd1ed8d0100000033c98d1b010000002bd1ed8d010000002bd1ed8d0100000023da4dff01000000230e57a4010000001a8ebe8401000000230e57a4010000001a8ebe84010000001be2ae710100000013eb0ee3010000000bf36f550100000007f79f8e010000000bf36f550100000007f79f8e01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,63,63,255,447],⟨[0,1,2],[3,5]⟩⟩,[(26979,.vote 7 8),(9612,.vote 9 10),(31705,.late 3 10),(31705,.late 3 11)],0x10000004352a8c1010000003f83f6b0410000003c3c7c0b0100000035264f550100000035264f55010000002e10229f010000002e10229f0100000026f9f5e9010000002e10229f0100000026f9f5e90100000026f9f5e9010000001fe3c933010000001fe3c9330100000018b2401801000000211d5f08010000001a6a1d130100000019c5407c010000001353f05d010000000aa143110100000007162cb6010000000aa143110100000007162cb601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,255,511],⟨[0,1,2],[3,5]⟩⟩,[(35953,.vote 7 8),(32023,.late 3 10),(32023,.late 3 11)],0x100000043ff85af0100000040270cebc10000003cd726c50100000035aec7db0100000035aec7db010000002e8668f1010000002e8668f101000000275e0a07010000002e8668f101000000275e0a0701000000275e0a07010000002035ab1d010000001f7e6e6c0100000017dbe70c010000002035ab1d01000000190d4c3301000000190d4c330100000011e4ed49010000000abc8e5f0100000007285eea0100000007285eea01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,255,767],⟨[0,1,2],[3,5]⟩⟩,[(56000,.vote 8 9),(92,.wait 8 9 8),(43907,.late 3 11)],0x100000035efcd1781000000334ce4796100000031079c9e810000002c1f6c25810000002c1f6c258100000027373bac8100000027373bac81000000224f4a68010000002739dd80810000002251ad07810000002251ad07810000001d69bbc3010000001d69bbc30100000018842d1e01000000187e6b0d010000001398dc68010000001398dc68010000000eb34dc30100000009dbe5140100000009d060f2010000000005c21101000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,255,1023],⟨[0,1,2],[3,5]⟩⟩,[(756,.height 4),(49622,.late 3 11),(49622,.late 5 11)],0x10000006c4c5a57910000006c4c5a5791000000641a15f1d100000058f82caf0100000058bb2620010000004da3c15c010000004dd4e9b2e1000000428c5c98010000004dd9d42201000000428c5c980100000042b79ed0010000003774f7d4010000003774f7d4010000002c5d9310010000003774f7d4010000002c5d9310010000002c5d93100100000021462e4c0100000021462e4c01000000162ec98801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,319],⟨[0,1,2],[3,5]⟩⟩,[(1204,.gap 6 8),(21955,.nested 7 8),(11579,.successor 8),(26239,.late 3 7),(39023,.late 3 10)],0x1000000382aca7581000000343fa0aa4100000030dfa14b8100000029947821810000002ca59eaa81000000255a758081000000255a75808100000021bcbcf1a10000001afe25cd8100000016c4232c8100000016c4232c810000001472707ac1000000147260000100000009337aee010000001b9a8144c10000000f55e0b8210000000f55d2fc8100000006225bb8010000000f55ce68a10000000622580e8100000006224d1201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,383],⟨[0,1,2],[3,5]⟩⟩,[(16791,.nested 7 8),(8396,.successor 8),(22714,.late 3 8),(52099,.late 3 10)],0x1000000471c4baec1000000429e5224e10000003ebfe0e7c100000036637620c100000036637620c10000002e070b59c10000002e070b59c10000002712eff4010000002fe04151810000002783d68a810000002783d68a81000000208fbb24c100000013897ba3810000000ea71da501000000208faa0dc1000000186bbf15210000000ea70eff0100000009c4b4aa0100000009c4b10081000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,447],⟨[0,1,2],[3,5]⟩⟩,[(28612,.gap 6 8),(7082,.late 3 7),(64306,.late 3 10)],0x10000003ca4e21e01000000385b8e278100000034aa74ca010000002cb007760100000030ad3e200100000028b2d0cc0100000028b2d0cc0100000024b59a22010000001cbb2cce0100000018bdf6240100000018bdf6240100000014c0bf7a010000001edb8d28010000000f2a3c8a0100000026519bc401000000158f6da2010000001bf08eb0010000000e5f9e6c0100000007fa6d5401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,511],⟨[0,1,2],[3,5]⟩⟩,[(21110,.vote 7 8),(9341,.nested 7 8),(34774,.late 3 10),(34774,.late 5 10)],0x100000047e12c0c8100000047e12c0c810000004231e902c10000003a6ab1bbc10000003a6fb4864100000032a9ebc24100000032a9ebc2410000002b2f4cdc410000003290ddcda10000002acb1509a10000002acb1509a100000023481c27610000001c7b043e81000000153adb3e01000000225a4995e100000019ed791d8100000017515a4c010000000f8b918801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,79],⟨[0,1,2],[3,5]⟩⟩,[(61622,.vote 5 6),(6037,.late 3 8),(23573,.late 3 9),(8768,.slope 7 8)],0x1000000173a7e3f01000000157359294100000013eb582101000000109c320301000000123351a5010000000ee42b870100000009fde5c701000000085652b801000000085652b80100000006aebfa90100000006aebfa90100000005072c9a0100000004f6b92d01000000034f261e01000000069e4c3c0100000004f6b92d0100000004f6b92d01000000034f261e01000000000000000,0x800000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,95],⟨[0,1,2],[3,5]⟩⟩,[(62429,.vote 5 6),(5276,.late 3 8),(23288,.late 3 9),(9006,.slope 7 8)],0x100000017b2af4a0100000015fb9e46810000001481764e0100000011503d520100000011503d52010000000e1f0456010000000aedcb5a0100000007bc925e0100000009552edc010000000623f5e00100000007bc925e01000000048b59620100000004c9d57a01000000033138fc0100000004c9d57a01000000033138fc01000000000000000,0x80000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,111],⟨[0,1,2],[3,5]⟩⟩,[(47234,.vote 4 5),(26698,.vote 5 6),(8993,.late 3 8),(14381,.late 3 9),(2694,.slope 7 8)],0x1000000163440750100000014ccf665c10000001397842b0100000010fac7e1010000000e5e0b97010000000bc14f4d010000000a3fee13010000000834a88e010000000d9d5afa010000000863e2660100000007a331c90100000005c7261c0100000003eb1a6f01000000029cbc4a0100000003eb1a6f01000000029cbc4a01000000000000000,0x4004000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,127],⟨[0,1,2],[3,5]⟩⟩,[(10099,.vote 4 5),(62170,.vote 5 6),(867,.late 3 8),(18199,.late 3 9),(8666,.slope 7 8)],0x10000000f7698e1010000000e51870d410000000d551d53010000000bc41969810000000a12b27c0100000007f136ee0100000005cfbb600100000003ae3fd2010000000781224d8100000003ae3fd20100000003ae3fd201000000018cc44401000000033239550100000002217b8e0100000002217b8e01000000000000000,0xc00000000000000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,191],⟨[0,1,2],[3,5]⟩⟩,[(31378,.vote 4 5),(28253,.vote 5 6),(30373,.vote 6 7),(3,.wait 6 7 6),(9993,.late 3 9)],0x10000000c48c655e10000000baf2b4b810000000b2adf6ae10000000a0cfeaec100000008ef1194e100000007d12cb98100000006b32bb64100000005955ac44100000006b2fba501000000047759c101000000047759c101000000035988cf01000000023c2df881000000023bcdd6010000000000301141000000000000000,0x400000000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,255],⟨[0,1,2],[3,5]⟩⟩,[(39966,.vote 4 5),(40475,.vote 5 6),(2087,.both 1 2),(1934,.nested 5 6),(15538,.late 3 9)],0x10000001056a6f3e10000001056a697210000000f08bf8a810000000d75b39c010000000b8fa81e8100000009e0f1ab010000000808bb70010000000667da3f010000000b7fef7601000000077c83710100000006f22ed8010000000535a3220100000004c6f90e010000000379176c01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,79],⟨[0,1,2],[3,5]⟩⟩,[(16707,.gap 4 6),(18510,.nested 5 6),(17608,.successor 6),(6430,.late 3 5),(40745,.late 3 8)],0x10000002141a430010000001e6c7fcc610000001bfbf42b010000001c716579c10000001170942101000000113d023981000000113cf73d0100000007c1ceb3010000001745a307810000000cedcf66c10000000cedc63f01000000052be8e6010000000cedcf66c1000000052bf03901000000052be8e601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,95],⟨[0,1,2],[3,5]⟩⟩,[(6817,.vote 5 6),(28672,.nested 5 6),(14336,.successor 6),(50175,.late 3 8)],0x100000028dac1680100000025d77fd761000000233f3cbb01000000200af40e010000001f3de00e010000001c09976101000000100572b4010000000c041607010000001ab3d525010000001406e1b0810000000c041607010000000802b95a010000000802c80001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,111],⟨[0,1,2],[3,5]⟩⟩,[(8870,.successor 3),(25646,.gap 4 6),(7096,.nested 5 6),(15965,.successor 6),(42423,.late 3 8)],0x10000001e2d72d8010000001ba159da610000001a6d7d5501000000178fa31f010000000ef67b07010000000c18af7701000000133a8fc80100000008b072020100000015c0e7a6010000000ada742e010000000e8ec4bc0100000005e9f05c0100000005bb79d401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,127],⟨[0,1,2],[3,5]⟩⟩,[(54784,.vote 5 6),(5354,.nested 5 6),(19931,.late 3 8),(19931,.late 5 8)],0x10000002118ab35610000002118ab35610000001dd692da81000000198868500100000019aeb3c7810000001560893d010000001052e55d010000000c2b064a0100000013b0875dc10000000edc54b1010000000d5d62060100000008e8ec0401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,23,3],⟨[0,1,2],[5]⟩⟩,[(30000,.vote 3 4),(26987,.vote 6 7),(459,.nested 3 4),(517,.successor 4),(7815,.both 5 6),(12917,.nested 6 7),(21306,.late 5 8)],0x1000000115498cf2100000011e351b3610000000ff036b4610000000be02e17110000000be01b45e100000009601db7d100000007801815f100000005a00c22e1000000064012cc8100000004b015b9b100000001e005be0100000008e47ef82100000008701fbc6100000006401cdd1100000006400b29d100000004b00f5cd100000002d009baf100000001e000a6e100000002d007e63100000001e00ba361000000000000000,0x1a600000000000,7⟩,
  ⟨⟨[0,0,1,7,7,15,23,5],⟨[0,1,2],[3]⟩⟩,[(23395,.vote 3 4),(8351,.vote 5 7),(18248,.vote 6 7),(534,.nested 3 4),(601,.successor 4),(9085,.both 5 6),(15017,.nested 6 7),(24769,.late 3 8)],0x100000014cb9926610000001425af948100000012876029a10000000dce4617310000000dce3c53310000000ae631c3b100000008b827ddd1000000068a194ca100000008b81b0c91000000068a15a321000000022e0390010000000a569f8c8100000009cf51e9a100000007443b6731000000074431a331000000057328dbb100000003451ef5d1000000022e122ca10000000345122491000000022e0e8321000000000000000,0x40000,5⟩,
  ⟨⟨[0,0,1,7,7,15,23,7],⟨[0,1,2],[3,5]⟩⟩,[(23961,.vote 3 4),(16612,.vote 6 7),(635,.nested 3 4),(714,.successor 4),(10797,.both 5 6),(17846,.nested 6 7),(29436,.late 3 8)],0x100000018b69ecfe100000016f2266d6100000016051052a10000001068311af10000001068405d310000000cf3f905110000000a5cb6d21100000007c58f562100000008a2b07201000000067a01166100000002972f64010000000ba852c2a100000008a2a2eef100000008a2b23131000000067a028b1100000003e2c058110000000297308e2100000003e2d65111000000029737e121000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,23,15],⟨[0,1,2],[3,5]⟩⟩,[(53233,.vote 3 4),(20700,.vote 6 7),(301,.successor 4),(8201,.both 6 7),(13313,.late 3 8),(4251,.slope 5 6)],0x100000009ac3aff8100000008df9790210000000837f44381000000052cf46f81000000046e5f779100000003963b5781000000049e64aee100000003814ad7e100000003c37093f100000002c8cec34100000001470080a1000000016ce36d510000000079aa95a1000000016ce36d5100000000f349d6a100000000f33e8201000000000000000,0x1210400000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,23,23],⟨[0,1,2],[3,5]⟩⟩,[(38999,.vote 3 4),(6693,.vote 6 7),(9539,.nested 3 4),(10276,.nested 6 7),(11371,.late 3 6),(22384,.late 3 8),(737,.slope 5 6)],0x1000000162d906bc10000001426b484a100000012ac0dd9010000000d4cf2428100000013bcaaaa810000000d183b630100000007e34bb28100000007e34bb2810000000c2169f64100000006c410340100000002b4d348010000000bdb20cc41000000068f59548100000002b4d3480100000006b9853a8100000002b4d34801000000000000000,0x18000,5⟩,
  ⟨⟨[0,0,1,7,7,15,23,31],⟨[0,1,2],[3,5]⟩⟩,[(54261,.vote 3 4),(5296,.vote 6 7),(8232,.nested 3 4),(717,.late 3 6),(15747,.late 3 7),(8232,.late 3 8),(7515,.slope 5 6)],0x10000000f5184b1010000000dd5e87c010000000cc9d7070100000006cef6bb010000000abaaaf90100000005e371c301000000057ce07001000000057ce0700100000008bd6f3401000000049998d80100000001d709f0010000000152164b0100000001d709f00100000001d709f001000000000000000,0x100000,6⟩,
  ⟨⟨[0,0,1,7,7,15,23,47,3],⟨[0,1,2],[5]⟩⟩,[(40781,.vote 7 8),(408,.successor 4),(11106,.both 6 7),(18096,.nested 7 8),(29610,.late 5 9)],0x100000019ef0c54f10000001ab353e2b100000017f148d0b10000001440400f2100000013bcd96931000000106bcb5861000000107b5996c10000000d18969c210000000cf5893da10000000a62b321a100000007e737b741000000089421df81000000066f1c9a110000000292d61c010000000da9e3d5810000000cf58b5f410000000b4de52ec10000000a62b764e100000008b349046100000008da31f46100000006a97f5621000000053d06e9a100000003f39bdba100000002c18b7f4100000003dc434ba10000000292da5f41000000000000000,0x500000000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,23,47,5],⟨[0,1,2],[3]⟩⟩,[(30216,.vote 7 8),(481,.successor 4),(13087,.both 6 7),(21324,.nested 7 8),(34892,.late 3 9)],0x10000001f76a7eca10000001e8f5cae210000001c36aba4a100000017dd0f187100000017423073e10000001359ad2ed1000000136c0738a10000000f6ea0e1f10000000f455b20310000000c3cfd203100000009502440610000000a1be2f8410000000794e9117100000003085e00010000001019dc63e10000000f455a5a610000000d521e96a10000000c3cfb94910000000a40932ed10000000a6e7258d100000007d9b5e1f1000000062c41203100000004a8122031000000033f684061000000048c8c3a3100000003085c7461000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,23,47,7],⟨[0,1,2],[3,5]⟩⟩,[(16094,.vote 6 7),(4329,.both 6 7),(38783,.nested 7 8),(40794,.late 3 9)],0x100000021f92837d10000001f861970110000001e7f6dd51100000018dae7dbd10000001c38b3fbe100000016d82a64f1000000133f7c50e1000000118b579031000000151eda29510000000ff62ebb110000000ad69dbb21000000027edf93c100000001dc3af1c100000000731202010000001c97144ca1000000172c1754610000001aa5f4f4e1000000157ef45ef100000011ca34ca71000000106baa8b3100000013c5a423510000000ed681b61100000009f079b721000000017caa0f510000000109e9f2a1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,23,47,15],⟨[0,1,2],[3,5]⟩⟩,[(15951,.vote 6 7),(24722,.vote 7 8),(411,.successor 4),(411,.successor 5),(11172,.both 6 7),(17876,.nested 7 8),(29458,.late 3 9)],0x1000000191d4c848100000017587d8fc100000015de41ef8100000016019005810000001287ac8fc1000000121f5c75c1000000136aae08810000000f8880c1810000000bda9af3410000000a5b0e794100000007c43f568100000008a129d2010000000678d41ba10000000296ba34010000000ba6a73581000000090fd0bfc10000000a5b22528100000007c452258100000003e23cf7410000000296caee8100000003e226fe410000000296bc4881000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,0,1,7,7,15,23,47,23],⟨[0,1,2],[3,5]⟩⟩,[(41751,.vote 3 4),(11460,.vote 6 7),(5920,.vote 7 8),(10217,.nested 3 4),(10217,.late 3 7),(10217,.late 3 8),(10217,.late 3 9)],0x100000018ae4a4cc100000016d724d1a1000000158a6f8e810000000fafd8a401000000151c5278410000000e8b8919010000000dfe421b010000000d30aa45010000000e1ec689b100000008ef7bb40100000006b39cc70100000005b58db70100000005b58db70100000002489f16010000000d461cafe100000007fe2ccd0100000006d9dd4201000000076c050781000000036ceea10100000002489f160100000002489f1601000000000000000,0x20000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,23,47,31],⟨[0,1,2],[3,5]⟩⟩,[(47161,.vote 3 4),(13252,.vote 6 7),(8489,.vote 7 8),(7775,.nested 3 4),(7775,.late 3 7),(7775,.late 3 8),(7775,.late 3 9)],0x1000000144d0a814100000012e681436100000011e9518d810000000d08ab030100000010ce42efd10000000c2a3936010000000b4bc769010000000a6d559c010000000adc8e828100000006f38e68010000000536aace010000000458390101000000045839010100000001bce39a0100000006151c9b010000000536aace01000000029b55670100000001bce39a0100000001bce39a01000000000000000,0x100000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,23,47,47],⟨[0,1,2],[3,5]⟩⟩,[(40527,.vote 3 4),(20665,.vote 6 7),(11070,.vote 7 8),(349,.wait 4 5 4),(5194,.both 6 7),(8310,.nested 7 8),(13885,.late 3 9)],0x10000000dae9d23e10000000cd92eda010000000c224c21410000000905eb0a810000000866654be10000000777baa9e10000000958a19f01000000077a18f0c1000000054a03dfa1000000045b593da100000003bd06e94100000004276cca61000000031d907ed1000000013f010a0100000004fc1dfc0100000003bd15d2c1000000013f04d54100000001de91e6e1000000013f0c2841000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,23,47,63],⟨[0,1,2],[3,5]⟩⟩,[(44903,.vote 3 4),(23486,.vote 6 7),(6598,.vote 7 8),(6253,.nested 3 4),(6253,.late 3 7),(6253,.late 3 8),(6253,.late 3 9)],0x100000010f251bdc10000000fd1f7fa210000000f06584e810000000a7b7f19010000000db6e86b6100000009c898c2010000000915b26b010000000862cc140100000008bc3f3f81000000059732b8010000000431660a01000000037e7fb301000000037e7fb3010000000165ccae010000000431660a010000000165ccae010000000165ccae01000000000000000,0x100000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,23,47,87],⟨[0,1,2],[3,5]⟩⟩,[(64339,.vote 3 4),(6648,.late 3 8),(21558,.late 3 9),(7455,.slope 7 8)],0x10000001610dc6601000000145f4c22c100000012e9e17c010000000d2bf1c6010000000b987451010000000a04f6dc010000000b987451010000000871796701000000087179670100000006ddfbf201000000054a7e7d01000000064df5d40100000004ba785f010000000326faea01000000064df5d40100000004ba785f010000000326faea01000000000000000,0x10000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,23,47,95],⟨[0,1,2],[3,5]⟩⟩,[(65467,.vote 3 4),(4991,.late 3 8),(21359,.late 3 9),(8184,.slope 7 8)],0x100000014753edd0100000012e03611c100000011835db3010000000b9f9b5f010000000b9f9b5f0100000008adba35010000000a26aaca010000000734c9a00100000008adba350100000005bbd90b010000000442e8760100000005e3c25401000000046ad1bf0100000002f1e12a01000000046ad1bf0100000002f1e12a01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,23,47,127],⟨[0,1,2],[3,5]⟩⟩,[(67187,.vote 3 4),(4742,.late 3 8),(20295,.late 3 9),(7776,.slope 7 8)],0x1000000139641e701000000121567d72100000010c9f170010000000c717dd7010000000c717dd70100000009a52d600100000009a52d600100000006d8dce90100000009a52d600100000006d8dce901000000040c8c72010000000598af9401000000043283af0100000002cc57ca0100000002cc492401000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,23,47,175],⟨[0,1,2],[3,5]⟩⟩,[(14074,.vote 3 4),(17028,.vote 6 7),(22966,.gap 6 7),(45932,.late 3 9)],0x100000028a6db460100000025e4d229810000002384bb42010000001c3bb0160100000019aaa01401000000171990120100000019aaa0140100000014888010010000000f66600c010000000cd5500a010000000a444008010000001719901201000000133ff80f010000000a4440080100000007b33006010000000522200401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,23,47,191],⟨[0,1,2],[3,5]⟩⟩,[(18826,.vote 6 7),(10226,.nested 3 4),(848,.successor 5),(23084,.both 6 7),(47016,.late 3 9)],0x100000028a7e723c100000025d5346cc100000023afe809410000001b83a5ef8100000020210029e100000018a3ed434100000018bec38a8100000015df05ee8100000012ffe6bec10000000d900ad3c10000000acb199f81000000196b325da1000000140f4c5d610000000a8246f0010000000589f62781000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,23,47,255],⟨[0,1,2],[3,5]⟩⟩,[(64667,.vote 3 4),(3770,.both 1 2),(3493,.nested 3 4),(28070,.late 3 9)],0x100000019fd2dac0100000019fd25cbc100000017baf0538100000011c80a440100000013eb9a81310000000faf721a010000000ec64347010000000c8c5b480100000010a948d7810000000c8c5b480100000009694476010000000bc47c4a01000000096944760100000006462da401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,23,63],⟨[0,1,2],[3,5]⟩⟩,[(73666,.vote 3 4),(1700,.vote 6 7),(2414,.nested 3 4),(11110,.late 3 7),(11110,.late 3 8)],0x10000001206329e8100000010b0a59e010000000f9bbea5010000000a81c608010000000b2510d3a10000000877b3a401000000086fd7ec01000000067e411c0100000005a419f10100000003b9943601000000027bb82401000000027bb82401000000000000000,0x40000,5⟩,
  ⟨⟨[0,0,1,7,7,15,23,87],⟨[0,1,2],[3,5]⟩⟩,[(20984,.vote 5 6),(1356,.nested 3 4),(1526,.successor 4),(23064,.both 5 6),(2709,.late 3 6),(50362,.late 3 8)],0x100000026faa8ae0100000023cae32f610000002141a4bc010000001b1deaf2810000001e2fafc601000000180bfbd1010000000ed67165810000000bc48ded010000001a9b124e8100000015bed999410000000b41bc9c0100000009359a6a810000000623be4501000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,23,95],⟨[0,1,2],[3,5]⟩⟩,[(21224,.vote 5 6),(885,.successor 4),(24073,.both 5 6),(2393,.late 3 6),(51424,.late 3 8)],0x100000027aae0e8a1000000246fa3dc4100000021c07b5ca10000001bd6112af10000001e989221e100000018ae2c95e10000000f36bfe6510000000c0ee49ca10000001ec382b9710000001641ae8bc10000000b7e814001000000064fa3fca1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,23,127],⟨[0,1,2],[3,5]⟩⟩,[(55035,.vote 3 4),(5324,.nested 3 4),(19820,.late 3 8),(19820,.late 5 8)],0x1000000209d558081000000209d5580810000001d85f6de0100000014c321d40100000017e2d1110100000011b87020010000001087cbd8010000000d4a54180100000013353d7a010000000d4a54180100000008dc381001000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,0,1,7,7,15,31,3],⟨[0,1,2],[5]⟩⟩,[(14997,.vote 3 4),(43626,.vote 6 7),(283,.successor 4),(7707,.both 5 6),(12557,.nested 6 7),(20830,.late 5 8)],0x100000010fcc448e100000011895272a10000000f974847610000000bb6153fd10000000bc43159f1000000093eefe51100000007657d0431000000058c236361000000049f7ed05100000001d962860100000008aa88ede10000000831be2f610000000629edadd1000000063809c7f1000000049f79961100000002c606b53100000001d95e576100000001d96953e1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,5],⟨[0,1,2],[3]⟩⟩,[(1369,.vote 3 4),(44040,.vote 6 7),(374,.successor 4),(10168,.both 5 6),(16567,.nested 6 7),(27482,.late 3 8)],0x100000015ca3612810000001510c4f5410000001339243bc10000000f7388a2c10000000f8610db610000000c32c4552100000009c23483410000000751a1df8100000006196d9c4100000002708fb2010000000b4e862d410000000aaf2d4cc10000000821d98cc1000000083461c56100000006195d182100000003a8cd46410000000270827b81000000027094cb01000000000000000,0x40000,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,7],⟨[0,1,2],[3,5]⟩⟩,[(30884,.vote 6 7),(473,.successor 4),(12873,.both 5 6),(20975,.nested 6 7),(34795,.late 3 8)],0x10000001b5b192f81000000194440d261000000181b29b8c100000013901e9df100000013a7a441510000000f71cbe4b10000000c5b0b5f1100000009444c552100000007b8e83c410000000316c968010000000d4b68ccc10000000a4bc265f10000000a6348095100000007b8d460b100000004a213db110000000316b985210000000316bd2ea1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,15,3],⟨[0,1,2],[5]⟩⟩,[(7720,.vote 6 7),(19016,.vote 6 8),(8793,.vote 7 8),(294,.successor 4),(7995,.both 5 6),(13026,.nested 6 7),(17287,.nested 7 8),(25869,.late 5 9)],0x100000017faa2a2110000001890fbc7710000001630ec53b1000000134f3d2fb10000001286e791c10000000fae5872e10000000ddfd30a810000000ae2a0c13100000009976dc47100000005c13da8810000000c26128591000000099750267100000007ac35e27100000005c125f6e100000004cbb5ced100000001eb10e4010000000eed0fb1a10000000e18e1d5410000000c26337b110000000b7a724a9100000009976b9db100000007ac5159b100000005c13befe100000004cbc38a7100000001eb1be0810000000664dfd99100000004cba5ec7100000002e08ba87100000001eb042ee100000001eb1a27e1000000000000000,0x240008000,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,15,5],⟨[0,1,2],[3]⟩⟩,[(4820,.vote 6 7),(20771,.vote 6 8),(8491,.both 5 6),(14873,.nested 6 7),(19979,.nested 7 8),(986,.late 3 6),(30080,.late 3 9)],0x10000001c5ad2e3f10000001b9b19a4b10000001970eb5a3100000015e3a33df1000000156cd5954100000011f337f5a10000000f7812f0c10000000c455687510000000a28e9da9100000005a4f117210000000e644ce8d10000000b7682a0110000000919b9f33100000006e99e896100000005a4f749d10000000241fbde0100000011722c3db10000001068fbe2310000000dfcb1b4f10000000d85e40c410000000b2d445ba100000008b21f56c100000006a060dc5100000005a4f2b5f10000000241f83481000000079e594ed100000005d18cf5110000000374c448310000000265a6cd610000000241fd29e1000000000000000,0x200,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,15,7],⟨[0,1,2],[3,5]⟩⟩,[(6891,.vote 6 7),(16196,.vote 6 8),(4328,.both 5 6),(13072,.nested 6 7),(20067,.nested 7 8),(7366,.late 3 6),(32079,.late 3 9)],0x100000022aaca0041000000204c779d610000001ed1c9f7810000001a360159a100000019ee5f54810000001566031441000000129785f1c10000000eab2018e10000000c14fb854100000006b6500021000000110d3f6d810000000d836bdd810000000ac66e0481000000082032e10100000006b6568e4100000002af550801000000141475d78100000010d057bda10000001088b5b8810000000d5803fc410000000a8986d9c100000007f4cb84e100000006b651fa6100000002af515e8100000008ff40558100000006cd174981000000041019708100000002c188d10100000002af569d01000000000000000,0x8,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,15,15],⟨[0,1,2],[3,5]⟩⟩,[(25887,.vote 6 7),(12360,.vote 7 8),(126,.successor 4),(3435,.both 5 6),(10393,.nested 6 7),(16061,.nested 7 8),(5995,.late 3 6),(25743,.late 3 9)],0x10000001c84286b810000001a9c4d87c100000018fbbb3781000000165d0dc05100000015221a45f10000001265561e51000000103b4704f10000000cfc3c3c610000000ad22a6631000000067e18d3810000000be7230b4100000009bd2407e10000000736bd3c01000000056912a8b100000005690e14d1000000022a022c010000000db50510510000000ad24e845100000008a83f6af1000000067e35b861000000056924f831000000022a147b810000000736c79dd100000005691b4f91000000033f0c3631000000022a0cc161000000022a0917e1000000000000000,0x280,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,15,23],⟨[0,1,2],[3,5]⟩⟩,[(23399,.vote 6 7),(10206,.vote 7 8),(5840,.nested 3 4),(7148,.both 5 6),(11437,.nested 6 7),(17802,.both 7 8),(24167,.late 3 9)],0x100000015fca71ae100000014892c8b4100000013730011e10000000fb8def7210000001279705fe10000000e942c20210000000b26007f410000000a4a7ab441000000089362c7d100000005253c06c100000007b7d53ef100000007b7dc80210000000449b11ff10000000449b556110000000449b0c23100000001b71402410000000b9d2056e1000000089366184100000005253ead810000000449b0c23100000001b71402410000000449b412a100000001b716a90100000001b712ff81000000000000000,0x2000,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,15,31],⟨[0,1,2],[3,5]⟩⟩,[(8281,.vote 5 6),(22645,.vote 6 7),(10232,.vote 7 8),(6946,.both 5 6),(11113,.nested 6 7),(17298,.both 7 8),(23483,.late 3 9)],0x1000000168a65f9c100000015216efea100000013ea8b58c100000011aeb7bdc1000000117859dc410000000f8df24a810000000c19ecaf2100000009ffeacf0100000008554d9c4100000004fff9f5c10000000a0943f7c1000000085536d501000000056f47cb01000000042a9a3e81000000042aa7fa2100000001aaa8a74100000009b8a4012100000004fff0d941000000042aa7fa2100000001aaa8a74100000004ffe99cc100000001aa9f8ac100000001aaaa8741000000000000000,0x4000,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,15,47],⟨[0,1,2],[3,5]⟩⟩,[(11099,.vote 5 6),(37136,.vote 6 7),(14219,.vote 7 8),(5829,.nested 6 7),(12216,.both 7 8),(19502,.late 3 9)],0x1000000144a907ac1000000131ecaf781000000121c9b90c100000010208294410000001008eef2610000000e1e5b7da10000000cea7de1410000000a5f77448100000005cccd948100000005496a0b01000000076dd18c01000000069d5b754100000005bac9274100000004528277a1000000028b0d038100000001d448ff0100000006837e64c100000004e29c478100000001a0d80d01000000027162444100000001a0ec2d81000000000000000,0x1a6000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,15,63],⟨[0,1,2],[3,5]⟩⟩,[(1029,.vote 3 4),(11065,.vote 5 6),(40428,.vote 6 7),(13664,.vote 7 8),(5249,.nested 6 7),(11002,.both 7 8),(17563,.late 3 9)],0x10000001289835601000000117b8be6e100000010930815010000000e9cea72c10000000e9eb367b10000000ce4e610910000000b7377b68100000009577140c1000000053927946100000004c2d980c1000000075239ec2100000005f4dd74e10000000544b5dd5100000003e46a57b1000000024a454e2100000001a5b1d04100000004665bd001000000017775e0410000000177700f81000000000000000,0x1a60000000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,15,95],⟨[0,1,2],[3,5]⟩⟩,[(14538,.vote 5 6),(34261,.vote 6 7),(13459,.vote 7 8),(2378,.successor 4),(6646,.both 5 6),(4268,.successor 6),(6523,.wait 7 8 7),(17926,.late 3 9)],0x1000000123c9ecb81000000112912ef41000000107fc9d7810000000e5a5e06010000000dd7695ca10000000cc2250901000000099199e90100000007f959e04100000007f94ae4c100000004c8cbb74100000006610e53a10000000594f6984100000003308cb9e100000002646df2c100000003fca200310000000198449a0100000003fc9f63c1000000019842834100000001983cffc1000000000000000,0x121000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,0,1,7,7,15,31,15,127],⟨[0,1,2],[3,5]⟩⟩,[(25591,.vote 5 6),(39889,.vote 6 7),(14059,.vote 7 8),(6614,.wait 7 8 7),(13848,.late 3 9)],0x10000000ff04391c10000000f1b66e0c10000000e6411c9c10000000cef8a88c10000000ccc0abe410000000b5198db8100000009b3a72e410000000815b5810100000005a8c98c8100000004d9d2268100000004d9cc6401000000040ad4fe01000000033bdd9801000000026ce63201000000026ce63201000000019deecc01000000019df48e81000000000000000,0x1000000000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,15,143],⟨[0,1,2],[3,5]⟩⟩,[(15691,.gap 5 7),(34002,.nested 6 7),(12735,.successor 7),(37572,.late 3 9)],0x10000001ef97b82810000001cb7f37d010000001ac689f68100000019dd738d81000000153423e1c10000001360bfc841000000115e71cb810000000c8cdf1e01000000068eb4890100000002e9b9c30100000024440152810000001b951ca74100000019be776c8100000012d07f12410000000b52c9d801000000058d2f3e0100000016ad758281000000104252cf410000000e4004d28100000009800337010000000381d8a201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,15,159],⟨[0,1,2],[3,5]⟩⟩,[(18325,.nested 6 7),(9162,.successor 7),(28752,.late 3 6),(5847,.late 3 7),(37914,.late 3 9)],0x10000003a669b1a41000000360bfc32e1000000324bfe07410000002bea2d6fc100000029e9fa15a100000023588f94610000001c46f631c1000000156c0ca041000000156bf1290100000009a3bf2a0100000025c1b687f10000001ceb84e741000000167e559b210000001011189361000000101101b001000000066d33e0010000001011189361000000066d462f81000000066d33e001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,15,175],⟨[0,1,2],[3,5]⟩⟩,[(18770,.nested 6 7),(9385,.successor 7),(19499,.late 3 7),(52346,.late 3 9)],0x10000003db6258fc10000003965cb46e100000035aea510c10000003003489a810000002cddc339810000002669056b01000000299c787881000000200234108100000013347f0c010000000e675f4901000000299c787881000000200234108100000020023681810000001801a7f6c10000000e675f4901000000099a3f86010000000e676a4581000000099a46d901000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,15,191],⟨[0,1,2],[3,5]⟩⟩,[(18364,.nested 6 7),(9182,.successor 7),(20158,.late 3 7),(52296,.late 3 9)],0x10000003e11b4e48100000039b7fe284100000035f8c7f281000000302eedb3010000002d1ad4c501000000268bf44a010000002a66b14501000000201f41cf0100000013460178010000000e74811a010000002a66b14501000000201f41cf0100000021ba68ef8100000018176f86810000000e74811a0100000009a300bc0100000009a2f21601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,15,223],⟨[0,1,2],[3,5]⟩⟩,[(22826,.nested 5 7),(11413,.successor 7),(12908,.late 3 6),(52853,.late 3 9)],0x1000000367794e2810000003284bf7f210000002f1e24ef8100000029ae7ff3010000002a7c894f81000000250ce4530100000017280a200100000012866e80010000001ee0187c810000000de4d2e001000000250ce453010000001ee0187c8100000012866e80010000000de4d2e00100000017281347c1000000094337400100000009433e9301000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,15,255],⟨[0,1,2],[3,5]⟩⟩,[(24690,.vote 6 7),(8918,.nested 6 7),(33196,.late 3 9),(33196,.late 5 9)],0x10000003eaaf623410000003eaaf62341000000393dbccfc10000003231ed4c81000000312818520100000029fc6422810000002b46027581000000227101ee410000001b3018ab0100000014442dd40100000029aadefe8100000020cb4af241000000216ac24f8100000018c0560d0100000016427898010000000ed6fb1001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,23],⟨[0,1,2],[3,5]⟩⟩,[(48194,.vote 3 4),(2993,.vote 6 7),(6172,.nested 3 4),(12119,.nested 6 7),(3255,.late 3 6),(21321,.late 3 8),(5947,.slope 5 6)],0x1000000101cdad4610000000ea316d4610000000d89e01961000000087db1c2610000000c624fbb4100000007766a77a100000005a4caa36100000005a4c8cea100000005245b4e01000000020e8aec0100000006a0e13ec100000002d8e37581000000020e874281000000020e8aec01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,31],⟨[0,1,2],[3,5]⟩⟩,[(63938,.vote 3 4),(6811,.vote 6 7),(8948,.nested 6 7),(14711,.late 3 8),(5592,.slope 5 6)],0x10000000a298adf8100000009476a39e10000000884a84a81000000053ae32081000000053ae3208100000003d600d281000000049873e00100000003d38e9a01000000032c2c42810000000149c2f20100000000a00bae01000000014008b601000000013ffa1001000000000000000,0xc000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,3],⟨[0,1,2],[5]⟩⟩,[(39713,.vote 7 8),(417,.successor 4),(417,.successor 5),(11353,.both 6 7),(18165,.nested 7 8),(29935,.late 5 9)],0x10000001a6c735a910000001b34bd1db1000000186a25ef71000000149baea15100000014541fbfe100000010a97c367100000010a975e5e10000000d278170710000000a85f9319100000007e47e842100000008c4f761c10000000693be6e4100000002a17c1c010000000e95c4dc910000000de4357f710000000b6681f3a10000000b1eed5de100000008c507e27100000008c506a9f10000000693cb2a7100000003f242eb9100000002a1864c2100000003f23d6d5100000002a182a2a1000000000000000,0x280000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,5],⟨[0,1,2],[3]⟩⟩,[(47153,.vote 6 7),(184,.gap 6 7),(25985,.nested 7 8),(26678,.late 3 9)],0x10000001c4d2032810000001c26c49dc10000001a0bb8a5410000001656992e810000001656992e8100000012a179b7c100000012a6bd5fc10000000ef19de9010000000b373aca4100000007875efb810000000041f9a601000000003cb5fe010000000027a75e010000001b607fc7c10000001959477e4100000015b7fbb68100000015b7fbb6810000001216afeec1000000121bf396c10000000e7aa7cf010000000ad4185f410000000738103f81000000000fcaf801000000000a875001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,7],⟨[0,1,2],[3,5]⟩⟩,[(5491,.vote 6 7),(29019,.gap 6 7),(31953,.nested 7 8),(33537,.late 3 9)],0x100000019f733598100000017f3b14a21000000171c3eb741000000127832b381000000127832b3810000000dd426afc100000011126430c10000000c6e582d01000000048c0ea84100000003264025810000000a9d5053010000000731c14201000000005aa32001000000158460a741000000110da63381000000110da633810000000c96ebbfc10000000fd52940c10000000b5e6ecd0100000003a976d8410000000270f9e58100000009bab88301000000067c7b0201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,15],⟨[0,1,2],[3,5]⟩⟩,[(6209,.vote 6 7),(27178,.vote 7 8),(461,.successor 4),(461,.successor 5),(12544,.both 6 7),(20071,.nested 7 8),(33076,.late 3 9)],0x10000001e3cf910010000001c408d10810000001a97d9ab0100000017cfbe79410000001608ad4801000000131aae434100000013cc4eacc10000000f9345e8210000000ba0ac14c100000008b87f8a8100000009b0819c01000000074461080100000002e826ee010000000d14cfe8810000000a2ca35e410000000b13d9e2c1000000084ee49521000000045c4ac1c100000002e831ae81000000045c3a470100000002e826b201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,23],⟨[0,1,2],[3,5]⟩⟩,[(43649,.vote 3 4),(18252,.vote 6 7),(8895,.vote 7 8),(7301,.nested 3 4),(7301,.late 3 7),(7301,.late 3 8),(7301,.late 3 9)],0x100000013c96b6fc10000001278bdd921000000118afd9a810000000c3d3fd1010000000fe9395c810000000b6c5db2010000000a9b7b930100000009ca997401000000068710f80100000004e54cba0100000004146a9b0100000004146a9b0100000001a1c43e01000000096228648100000005b62ed90100000004e54cba010000000272a65d0100000001a1c43e0100000001a1c43e01000000000000000,0x40000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,0,1,7,7,15,31,47,31],⟨[0,1,2],[3,5]⟩⟩,[(56640,.vote 3 4),(15938,.vote 6 7),(8274,.vote 7 8),(174,.successor 5),(4744,.both 7 8),(4918,.late 3 7),(9313,.late 3 9)],0x10000000e097052810000000d2eb080e10000000c72495d810000000943fb7381000000093a069f8100000007b1d3eb01000000082aa8ca0100000006987c3f0100000004659d8001000000034c3bcf0100000003c4f3c74100000002bf80c0c1000000011964630100000003d8f49081000000034c4f160100000001a622888100000001197309010000000119690401000000000000000,0x10000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,47,3],⟨[0,1,2],[5]⟩⟩,[(6701,.vote 8 9),(27160,.gap 6 8),(7025,.nested 7 8),(29407,.nested 8 9),(29707,.late 5 10)],0x1000000172620a421000000174a17c6c100000014ca81090100000010a63ea4c100000010a63ea4c10000000c81fc40810000001011604ac10000000bb6fa57a1000000043977780100000003508204810000000ac76bbe41000000076c25fd0100000000b59a7a810000000e3f692ec10000000a328a57010000000218cca781000000094613ac01000000063470a00100000000112a880100000016bf217421000000146c171d01000000105069fcc1000000105069fcc10000000c34bcdc810000000fccb62ac10000000b7ae57ba100000003fd629c01000000031d026c810000000a8b56e2410000000738a665010000000093456a810000000e035452c100000009ff0abf0100000001f6779781000000091b29580100000006121b9001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,47,5],⟨[0,1,2],[3]⟩⟩,[(1751,.vote 8 9),(27976,.gap 6 8),(7309,.nested 7 8),(31306,.nested 8 9),(31658,.late 3 10)],0x10000001938795c610000001911af45a1000000168ea63de10000001224fd20610000001224fd20610000000dbb5402e1000000116c00dd410000000ccb5c206100000004e801c7e100000003d30630210000000bce1590810000000835892a010000000104705d010000000ec2a55fc10000000a90d437e1000000023310498100000009938da8010000000669153001000000001424400100000018a2e7e5a10000001629f0fde100000011ca5a006100000011ca5a00610000000d6ac302e1000000111b6fdd410000000c84dd406100000004ab9507e100000003a0ab90210000000b8796b08100000007f91c6a0100000000dc27dd010000000e7c267fc10000000a565c4301000000020ac7c98100000009613308010000000640ccb001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,47,7],⟨[0,1,2],[3,5]⟩⟩,[(27756,.gap 6 8),(7153,.nested 7 8),(31874,.nested 8 9),(33217,.late 3 10)],0x10000001b293f6ee1000000192aa897810000001856e1e56100000013bc8e48e100000013bc8e48e10000000f223aac6100000012e16f02410000000e0f7fdce100000005ed93736100000004a08463a10000000d1d063181000000094f58b80100000001b3fdc5010000000f45b1f5410000000b00e8d8610000000299510b810000000a0e6f2d0100000006cde7bc01000000004cd8da0100000016d6a5a3610000001262be73e10000001262be73e10000000deed7446100000011ae0b9a410000000d0288e1e1000000050708e56100000003e06642a10000000c100f36810000000868ce2a01000000011a4c11010000000e4d5f66c10000000a3374b70100000001ff9f5781000000094e510c010000000634360801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,47,15],⟨[0,1,2],[3,5]⟩⟩,[(7520,.vote 6 7),(18731,.vote 7 9),(10387,.nested 7 8),(18697,.nested 8 9),(12984,.late 3 7),(31681,.late 3 10)],0x10000002a899b6ea100000027db0c0a41000000258bbb33a1000000214f7442610000001ff82fd3310000001b800ad2f10000001c282cf8010000001706da080100000012489733810000000e82c090010000000ff63ecbe10000000d0f4c6641000000074164dbe1000000140fa111c10000000fc5752c2100000008b4d6468100000009ac806001000000074160480100000002e6f3500100000015b3a702610000001157b73af1000000122059b0010000000e520018010000000993bd4381000000074160480100000009ac85de41000000074164dbe100000002e6f6f9810000000b5ac721c1000000088414e42100000002e6efa681000000045a6cf80100000002e6f35001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,47,23],⟨[0,1,2],[3,5]⟩⟩,[(21547,.vote 6 7),(15847,.vote 7 8),(17745,.vote 8 9),(7461,.nested 7 8),(2296,.both 8 9),(9327,.late 3 7),(14324,.late 3 9),(11454,.late 3 10)],0x100000022d360040100000020b7c3c8a10000001ee70351010000001af83c9d410000001b01e4a0410000001710b3ebc100000018faaaeac100000014d8f0b8010000000f2e5282c10000000c822c4c810000000d28d3ba010000000a6c7eca41000000064119db010000000d83359f410000000a6c59f30100000005362abda1000000074240a6c100000005363879410000000215ae670100000010957c9d410000000daf231c410000000c82371c0100000007e2701a41000000064121178100000005364ac8c10000000215bd0d010000000640fff5010000000215a6fd810000000215b1fa01000000000000000,0xa000,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,47,31],⟨[0,1,2],[3,5]⟩⟩,[(21879,.vote 6 7),(16356,.vote 7 8),(17682,.vote 8 9),(7446,.nested 7 8),(1486,.both 8 9),(9308,.late 3 7),(15159,.late 3 9),(10684,.late 3 10)],0x100000022d124a1a100000020b4d363010000001ee37704a10000001af5c967a10000001af5c967a1000000170b3bc00100000018f0d1a0c100000014cde1fb410000000f29a09b410000000c7b82dac10000000d25c735810000000a66f1ccd1000000063dbf62410000000d7f89e8110000000a66e9b4f100000005336db8b10000000741cce911000000053376e0710000000214903ec10000000daeb2a5a10000000c7ba1004100000007e1a7bfa1000000063dd21e810000000533892ff100000002149ee4c1000000063dc45201000000021494550100000002149ba801000000000000000,0x5000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,0,1,7,7,15,31,47,47,47],⟨[0,1,2],[3,5]⟩⟩,[(3069,.vote 6 7),(6771,.vote 7 8),(4326,.vote 8 9),(17360,.wait 4 5 4),(9644,.nested 7 8),(17360,.nested 8 9),(12055,.late 3 7),(29415,.late 3 10)],0x1000000212ca979810000001eaf3698410000001cb8c8a58100000018f75c408100000014b8d6548100000012070b6a810000001fd0fa4981000000153c965b810000000ca37596810000000dfc625e8100000015a7463b810000000cd9cdf1010000000776347381000000159d21cc010000000ca3c6278100000006bc7b49010000000deeeb4a0100000006bc7b490100000002b1caea0100000016b41408010000000dc6708e0100000007df2206010000000def01430100000006bc8d988100000002b1d990010000000e9e875801000000074030538100000002b1caea010000000849364b0100000002b1caea01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,47,63],⟨[0,1,2],[3,5]⟩⟩,[(23997,.vote 6 7),(20784,.vote 7 8),(11649,.vote 8 9),(7577,.nested 7 8),(9472,.late 3 7),(17049,.late 3 9),(9472,.late 3 10)],0x1000000239153bec10000002168112e610000001f8b8f23c10000001b85ca88c10000001b85ca88c1000000178005edc10000001967cc88c1000000152bd607010000000f747cb7c10000000cb3e903810000000d689e00010000000a95f600010000000659fa00010000000dc2d20a810000000a95da88c1000000054aed44610000000768f90001000000054afb0001000000021dfe00010000000cb3de07010000000659ef0381000000054afb0001000000021dfe00010000000659e40701000000021df30381000000021dfe0001000000000000000,0xa80,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,47,95],⟨[0,1,2],[3,5]⟩⟩,[(33118,.vote 6 7),(25539,.vote 7 8),(18929,.vote 8 9),(4981,.nested 7 8),(11207,.late 3 9),(6226,.late 3 10)],0x100000013e67cd7c100000012da84f76100000011f3b9bcc10000001000f6a1c10000001000f6a1c10000000e0e3386c10000000e9cb575c10000000c8651df010000000a28ad50c100000008598ab181000000059104b00100000004dee41a01000000042cc3840100000006f550d88100000005910dd7c1000000037aa781e100000002c8825801000000021661c2010000000164412c010000000549c936c1000000042cc72d810000000164412c01000000016444d581000000000000000,0x220000000000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,47,127],⟨[0,1,2],[3,5]⟩⟩,[(32420,.vote 6 7),(26836,.vote 7 8),(17355,.vote 8 9),(5198,.nested 7 8),(11695,.late 3 9),(6497,.late 3 10)],0x100000014c448048100000013aca56e8100000012bbcdd48100000010b353a48100000010b353a4810000000eaad974810000000f3f90be810000000d11e8bc010000000a99e5148100000008b698b70100000005cf0b980100000005152a2501000000045b48b2010000000742e4770100000005cf1de78100000003a17066c100000002e785cc01000000022da459010000000173c2e601000000045b5005010000000173c2e6010000000173ca3901000000000000000,0x880000000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,47,175],⟨[0,1,2],[3,5]⟩⟩,[(20621,.vote 6 7),(1288,.wait 4 5 4),(19170,.both 6 7),(8881,.successor 7),(20579,.late 3 9),(29460,.late 3 10)],0x10000002d44a08ca10000002a4376270100000027b074d6a10000002229869e2100000021b43e5be10000001c69c728810000001f6eae2c41000000194c9c6bb1000000115844ef810000000f5532fd21000000194c713da100000014b2edc4e10000000b7fd97d0100000014b30f8fc1000000101980c2c100000006e65dde410000000f551ec3810000000b7fd9659100000004998a32010000000f551ec3810000000b7fd9659100000004998a320100000006e64c89a100000004998a1f41000000000000000,0x80000,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,47,191],⟨[0,1,2],[3,5]⟩⟩,[(17468,.vote 6 7),(19080,.both 6 7),(8839,.successor 7),(15670,.late 3 9),(34132,.late 3 10),(4812,.slope 8 9)],0x10000002ca368a68100000029a5e2dcc100000027128fe8810000002181b72a810000002181b72a810000001c18fdc3010000001eeae16001000000192dda0fc100000010a70d9a010000000e5d190f810000001988f41d110000001341b7dc810000000a19b8948100000014499f7b010000001005e29e0100000006ddeb8a010000000fb5a7f8410000000b71ede3c10000000493eea6010000000b720033410000000493fd4c01000000049402dd01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,47,255],⟨[0,1,2],[3,5]⟩⟩,[(66745,.vote 6 7),(1751,.vote 8 9),(2956,.late 3 9),(28548,.late 3 10)],0x100000020ef7697010000001f0b3481010000001d6a20670100000019e4ca370100000019e4ca3701000000165f740701000000165f74070100000012da1dd7010000000f54c7a7010000000bcf7177010000000f54c7a7010000000bcf717701000000084a1b4701000000132496c8010000000ff3d2fc0100000009924b64010000000cc30f300100000009924b6401000000066187980100000000a924c801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,47,303],⟨[0,1,2],[3,5]⟩⟩,[(13935,.nested 7 8),(6967,.successor 8),(29850,.late 3 7),(12432,.late 3 8),(36817,.late 3 10)],0x100000045e7cad5d10000004127efa2b10000003d10c074d1000000347c2726c100000033b4d3ee010000002addc98d010000002d976f92c100000024b21456a10000001a9375ca81000000163d6eebc10000001ce963dc01000000163d5e71010000000a01fd240100000024b238f5a10000001e0633d8c100000010ae2161a1000000163d6f880100000010ae13a60100000006ac07dc01000000163d8002c100000010ae2161a100000006ac12d8810000000a020bca0100000006ac07dc01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,47,319],⟨[0,1,2],[3,5]⟩⟩,[(13172,.nested 7 8),(6586,.successor 8),(30040,.late 3 7),(13576,.late 3 8),(36626,.late 3 10)],0x100000046b348575100000041e1db5e910000003dbb8a615100000035029ab50100000034462fd8010000002b4e71e2010000002de1eb910100000024ee0927810000001ae36952010000001661c2d9010000001d8b2be0010000001661ace0010000000a125a98010000002772a720810000001e3725c10100000010c953f781000000178028b80100000010c941a80100000006b6e7100100000010c953f78100000006b6f5b60100000006b6e71001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,47,383],⟨[0,1,2],[3,5]⟩⟩,[(18741,.nested 7 8),(9371,.successor 8),(19545,.late 3 8),(52343,.late 3 10)],0x100000041c117d9c10000003d70145bc100000039b85c69c100000031afa0f9c100000034eae86c410000002ce22cfc410000002b390c9681000000266b989901000000267ad72f81000000200442cc410000001803479d010000001335d39f810000000e685fa201000000266b77a381000000200431b541000000180323e8610000001335c150010000000e6850fc01000000099ae0a801000000099ad5ab81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,47,431],⟨[0,1,2],[3,5]⟩⟩,[(1900,.gap 6 8),(47150,.late 3 7),(50950,.late 3 10)],0x1000000528b83f8010000004ca796b8810000004794da1c010000003c9e3040010000003c9e30400100000031a78664010000003722db52010000002c2c3176010000001bba32ac01000000163eddbe010000002fdccec00100000024d406380100000010a85ace01000000306dc420010000002552dcec01000000111512d601000000252e9f94010000001bf08eb0010000000b6361e4010000001071feca010000000af6a9dc01000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,0,1,7,7,15,31,47,47,447],⟨[0,1,2],[3,5]⟩⟩,[(1536,.gap 6 8),(47695,.late 3 7),(50768,.late 3 10)],0x100000052c9db71010000004ce059c46100000047c8cee4010000003cc7c257010000003cc7c2570100000031c6b5ca0100000037473867010000002c462bda010000001bc49cb001000000164412c00100000030ba1f7d0100000024e8c4470100000010ad8fd00100000031352b7d01000000254f4e4701000000110573d001000000271d7aed810000001bf07c60810000000b58f7e0010000000b01053a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,47,511],⟨[0,1,2],[3,5]⟩⟩,[(15262,.gap 6 8),(56814,.late 3 10),(27924,.late 5 10)],0x1000000538e22428100000051d20e6ac10000004bc2fd300100000042b7c718810000004139b5a5c100000037c155ffc10000003a3e1dbf010000002f59de3e010000002961987301000000219ddf0701000000307cf7ba0100000025e17e980100000018ffd27e01000000359aea68010000002a251e29010000001c691ef2010000002aff7146010000001fd26b660100000012f0bf4c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,63],⟨[0,1,2],[3,5]⟩⟩,[(52547,.vote 3 4),(19345,.vote 6 7),(17580,.vote 7 8),(774,.both 6 7),(1441,.both 7 8),(8313,.late 3 9)],0x100000009b2b192010000000932e96da100000008c4db570100000006e92ee10100000006e92ee10100000005fcf950e1000000062a2eaa61000000053c586f61000000041e0b8521000000034e0a5ea100000002c4768e7100000001ee5dfb21000000018f4787a1000000008e81d881000000002f7b4f61000000002f8b39c1000000000000000,0x100009000002000000000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,95,3],⟨[0,1,2],[5]⟩⟩,[(15735,.gap 7 8),(41951,.nested 8 9),(42314,.late 5 10)],0x100000026581289c1000000268a61750100000022fbd30a410000001d152779010000001d15277901000000172e7be7c100000019ec52c5f1000000148f3c4e410000001147d056810000000edaa3a5a100000010a6b953010000000c823c56c1000000085dbf5a81000000057a79340100000003ade7ee010000000014c5620100000025e5d4eec10000002293f820410000001cb7af40010000001cb7af400100000016db665fc100000019a39feef10000001450ec284100000010ff1d7f810000000ea6b630a10000001068692d010000000c4e4ee1c1000000083434968100000005468bbf0100000003845d2a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,95,5],⟨[0,1,2],[3]⟩⟩,[(13277,.gap 7 8),(42720,.nested 8 9),(44002,.late 3 10)],0x10000002772a37701000000273162544100000023b949d9010000001d9cd2eb010000001d9cd2eb0100000017805bfd010000001b7ee90f4100000015c0b6d2010000001163e50f010000000fa2db720100000012cbc868010000000e2b2d2101000000098a91da01000000052af73301000000038a6de60100000000495b4c01000000259dec3241000000224a815d010000001c52b815010000001c52b81501000000165aeecd010000001a7e29854100000014df13260100000010632585010000000ee749de0100000011efb684010000000d73c8e30100000008f7db4201000000047392f50100000002f7b74e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,95,7],⟨[0,1,2],[3,5]⟩⟩,[(12142,.gap 7 8),(42768,.nested 8 9),(45091,.late 3 10)],0x1000000286273110100000025ad5756e1000000248a4944010000001e4e525f010000001e4e525f0100000018125b7a010000001c80234781000000167482a70100000011d664950100000010388bc20100000014073d3e010000000f26a903010000000a4614c801000000055e76cb0100000003c09df8010000000084ec520100000021f1abaa010000001bf82aee010000001bf82aee0100000015feaa32010000001a9cc8440100000014a347880100000010052976010000000ea9c6cc0100000012787848010000000dda5a3601000000093c3c2401000000041227fe0100000002b6c55401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,95,15],⟨[0,1,2],[3,5]⟩⟩,[(49957,.vote 7 8),(189,.gap 7 8),(24330,.nested 8 9),(25525,.late 3 10)],0x10000001dbd2af2810000001c34d093a10000001ae2e4438100000018e8d57b81000000179232a3810000001565f18401000000153d8acda100000011dda5458100000011e30d8c810000000e5ac14e010000000e4ff0c0010000000acd0cc881000000074a28d101000000005f6a4501000000005a01fe01000000004460e20100000017b521828100000014546dfc01000000144e37b6a100000010ee522e8100000010f3ba75810000000d8d9ea8010000000d82ce1a010000000a221a938100000006c1670d01000000001038d501000000000ad08e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,95,23],⟨[0,1,2],[3,5]⟩⟩,[(35273,.vote 8 9),(79,.successor 5),(79,.successor 6),(2138,.both 7 8),(15282,.nested 8 9),(14826,.late 3 8),(32324,.late 3 10)],0x10000002c8a20f74100000029b55ef4010000002745280d41000000220271c0410000002384ab37c10000001dd6e95a410000001c10b11911000000182017fa610000001820158961000000130bcfc061000000122cc572210000000f3cb55ea10000000b6d7d6f410000000cb29364810000000985e34c5100000003cf26ac0100000014481087c10000001081e200410000000cb2a3f6610000000cb2a185610000000985ef126100000005b6d4b0a100000003cf30174100000005b6c9b42100000003cf28c441000000000000000,0x8000,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,95,31],⟨[0,1,2],[3,5]⟩⟩,[(22459,.vote 8 9),(436,.successor 5),(436,.successor 6),(11875,.both 7 8),(22218,.nested 8 9),(4022,.late 3 8),(38552,.late 3 10)],0x100000028cd9cd7e1000000263f31a8a1000000240b8f8de10000001f55fb9fe100000020a358f6b10000001c9928c4310000001a54f01f51000000171f57b711000000171f4456210000001241342df100000010ea61ba710000000e9a8946f10000000af3ef4fe10000000c2b63ac41000000092095831100000003a6a394010000000fd1fe66a10000000c2b6cfb110000000c2b6a8a1100000009209b3bf10000000579f054f100000003a6a827e10000000579e5587100000003a6a0d4e1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,95,47],⟨[0,1,2],[3,5]⟩⟩,[(25376,.vote 7 8),(44876,.vote 8 9),(5966,.wait 8 9 9),(5966,.late 3 8),(17816,.late 3 10)],0x100000018570ef1c100000016e97f618100000015aea65fc100000013063dcdc100000013a0eb618100000010f882cf81000000106dd7f2010000000e601cf3c10000000eeac7d1410000000c5261f5810000000afd01618100000008ef46634100000006e18b65010000000710090d610000000522537ba100000002c6156881000000055582500100000004aad20601000000040021bc0100000002aac12801000000020010de0100000001556094010000000155609401000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,0,1,7,7,15,31,47,95,63],⟨[0,1,2],[3,5]⟩⟩,[(59211,.vote 3 4),(1178,.vote 7 8),(15590,.vote 8 9),(219,.successor 6),(5951,.both 8 9),(6170,.late 3 8),(11683,.late 3 10)],0x100000010b976a1f10000000fa70a08110000000ebaaf5af10000000cae87fea10000000cd71b72210000000ade982c210000000a72e38a6100000008dd8fbb6100000008e2093f410000000717ad266100000006bf923ef1000000058419012100000004230c252100000004ba96624100000003729522710000000161040c6100000004ba83964100000003a523077100000002118ee2310000000161040c6100000001610cdc01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,95,95],⟨[0,1,2],[3,5]⟩⟩,[(31473,.vote 3 4),(10137,.vote 5 6),(12818,.vote 8 9),(626,.gap 5 6),(8523,.both 7 8),(13636,.nested 8 9),(22786,.late 3 10)],0x100000015652390e10000001406e3522100000012d939eae1000000104d5044e10000001153118be10000000ec727e5e10000000dc169d8d10000000bbc877d110000000cf3b0e8210000000a39af373100000008a99018f1000000072367b9f100000006229cc3e100000006d122ca41000000051ce0c351000000020b91340100000006d1008611000000051cc43531000000020b7a5be10000000311470ef1000000020b8901e1000000000000000,0x100000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,95,127],⟨[0,1,2],[3,5]⟩⟩,[(75493,.vote 3 4),(3892,.vote 8 9),(3660,.late 3 8),(8477,.late 3 9),(6069,.late 3 10),(2408,.slope 7 8)],0x100000010ee2293010000000fd648e5c10000000ee541d9010000000b8a6476810000000b8a647681000000098183bc810000000a01b96441000000081df7d6c10000000778a3028100000006156d2c0100000006c1bef1010000000566799301000000040b34350100000004bf59268100000003641b1b81000000015b455e0100000002b7df4f81000000015b455e01000000015b36b801000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,95,175],⟨[0,1,2],[3,5]⟩⟩,[(69170,.vote 3 4),(20307,.vote 6 7),(5261,.late 3 9),(5261,.late 3 10)],0x10000000a9554de0100000009f3982e4100000009684b7001000000070e389401000000070e38940100000005e12f26010000000677b3dd01000000054aaa6f0100000004b425b80100000003eb74c40100000004b425b80100000003eb74c40100000002f0979301000000025a12dc0100000001c38e2501000000012d096e01000000025a12dc0100000001c38e2501000000012d096e01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,95,191],⟨[0,1,2],[3,5]⟩⟩,[(68356,.vote 3 4),(19063,.vote 6 7),(6291,.late 3 9),(6291,.late 3 10)],0x10000000ca7c3e2010000000be65cf9c10000000b3fca9001000000086fd7ec01000000086fd7ec010000000707de9a0100000007bbdb43010000000653e1f101000000059fe5480100000004afe9bc010000000617e30e0100000004afe9bc010000000383ef4d0100000002cff2a401000000021bf5fb010000000167f95201000000021bf5fb010000000167f95201000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,95,255],⟨[0,1,2],[3,5]⟩⟩,[(86416,.vote 3 4),(6792,.late 3 9),(6792,.late 3 10)],0x10000000da9c5b0010000000cd8f7da010000000c25218001000000091bd92001000000091bd92001000000079734f001000000083dc4724100000006ae05a001000000061290c001000000050f78a00100000006d4e2d80100000005503ea80100000003cb9a780100000003094860010000000246f648010000000184a430010000000184a43001000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,95,351],⟨[0,1,2],[3,5]⟩⟩,[(13453,.vote 7 8),(13092,.gap 7 8),(23636,.late 3 8),(49819,.late 3 10)],0x10000003f083a06010000003a9f204b6100000036d2a989010000002e9d190c0100000032b7e4f4010000002a825477010000002667888f01000000224cc3fa0100000026678fe2010000001e31ff650100000015fc67950100000011e1a300010000000dc6de6b010000001fa8a60a01000000182e52e6810000000b22aa82010000000c5063b801000000083597d001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,95,383],⟨[0,1,2],[3,5]⟩⟩,[(53426,.vote 7 8),(179,.gap 7 8),(46395,.late 3 10)],0x100000033c53b260100000030fc141ae10000002e95dc050100000029667ce401000000296b9bed01000000243c3ccc0100000024371dc3010000001f0cddab010000001f11fcb40100000019e29d930100000019d85f810100000014ae1f69010000000f83df51010000000fa7b890010000000a733a66010000000a5ebe4201000000000a3e1201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,95,511],⟨[0,1,2],[3,5]⟩⟩,[(30353,.vote 7 8),(7111,.wait 1 2 1),(7111,.gap 7 8),(55425,.late 3 10)],0x1000000392c892001000000392c8942e10000003491b557010000002e5ffc84010000002f2b6f090100000028f9b6360100000026b753ce0100000021d562740100000023936fe8010000001d61b715010000001bcad20b0100000016648bbd0100000010fe456f010000001b293adb01000000142c0f83010000000c6371a601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,3],⟨[0,1,2],[5]⟩⟩,[(2047,.vote 7 9),(7894,.wait 7 8 7),(44781,.nested 8 9),(45278,.late 5 10)],0x10000002bc31536810000002bfa77e041000000282b5a5c0100000021dfe093c100000021d548f1210000001b859281610000001bba88ae810000001555a2f981000000152b446f010000000ef0bd448100000015d3e47d010000001066076f410000000af82a61810000000226f1da81000000001c7046010000002b26abb581000000279d28fe01000000215fe758c100000021554fb6210000001b13d169610000001b48c7968100000014f21a048100000014c7bb7a010000000e9b6c7281000000157e93ab01000000101eeec0410000000abf49d58100000001ee114e81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,5],⟨[0,1,2],[3]⟩⟩,[(8421,.wait 7 8 7),(45067,.nested 8 9),(46511,.late 3 10)],0x10000002d8b894b110000002d454a10f1000000299b30b251000000232aace1c1000000231f6038110000001caa5756d10000001ce2d6a74100000016573472a1000000162a01cbe10000000fcb923e0100000016630ee10100000010def33ec10000000b5ad79c8100000002b44dd4c10000000052a058010000002b7ed82cf100000027fe0efa5100000021b6db55c100000021ab8eac110000001b5fd5f6d10000001b985547410000001536033ea10000001508d097e10000000ed3b13601000000156b2dd90100000010106262c10000000ab596ec81000000020f0d24c1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,7],⟨[0,1,2],[3,5]⟩⟩,[(7695,.wait 7 8 7),(44885,.nested 8 9),(47420,.late 3 10)],0x10000002e86fbd5a10000002bae135b210000002a7b54456100000023f1b83d4100000023e764f6310000001d59a79e710000001d8d4801c100000016eae41be100000016c196ffa10000001048803601000000175763b50100000011a5ce3a410000000bf438bf810000000303b86a4100000000910dca0100000027a60f53610000002164fa3041000000215aa6e9310000001b157076710000001b4910d9c100000014ef33d8e100000014c5e6bca10000000e9556d80100000015a43a5701000000103b2bc1410000000ad21d2b8100000001e19cd641000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,0,1,7,7,15,31,47,127,15],⟨[0,1,2],[3,5]⟩⟩,[(7760,.wait 7 8 7),(44952,.nested 8 9),(47287,.late 3 10)],0x10000002c9a1b750100000029c33e5761000000275137200100000023ce9e6f01000000214129b0010000001d39caed010000001d6ddaf40100000016ce9dd70100000016a4f76b01000000102f60ba01000000173733f601000000118acdff010000000bde68080100000002f0e6800100000000859c1a0100000021755ffa010000001b235a85010000001b576a8c0100000014fafb7c0100000014d15510010000000e9e8c6c0100000015a65fa801000000103cc7be010000000ad32fd40100000001e5ae4c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,23],⟨[0,1,2],[3,5]⟩⟩,[(32873,.vote 8 9),(14917,.nested 8 9),(18646,.late 3 8),(33564,.late 3 10)],0x1000000312e2cb7810000002e0ba34ec10000002b586f41810000002582b1cb81000000272d6fa50100000020ed0057410000001ed78868a10000001a65702cc10000001b174254a100000014d6d306e1000000140179698100000010abe52d410000000c80ed41810000000a6b673981000000042afd6a01000000168179fd0100000012568964410000000de477eec10000000e964a16a10000000a6b597de100000006406ba441000000042af26d81000000042aeec401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,31],⟨[0,1,2],[3,5]⟩⟩,[(17379,.vote 7 8),(117,.wait 7 8 7),(39234,.nested 8 9),(43271,.late 3 10)],0x10000002bb34fbdd1000000291a2dd23100000026dd5178d100000021cd1efd2100000022419a82110000001e843bd6910000001c2bba5a110000001896168a21000000189575c76100000012a7284a410000001662d4490100000012a8ce8c810000000cbd899d0100000000f5a4ff8100000000e6ffbe010000001b8a39d1c10000001608b0c6a1000000161934f5d1000000109e6757b100000010674f31810000000aef8a2101000000000752a0c1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,47],⟨[0,1,2],[3,5]⟩⟩,[(38163,.vote 8 9),(11359,.wait 7 8 7),(19027,.nested 8 9),(31451,.late 3 10)],0x10000001ef6c5d0e10000001d135449c10000001b72f3cfe100000017f51db9e100000017e45c5b2100000014608a5a21000000152cd0ada1000000119687bfa100000010bfde1d110000000de29f5a710000000de29ee9010000000b1bb13ac10000000854c38c8100000006f14d26d100000002c6e830010000000b1bc8a7c10000000941cf2fa100000006f15ae271000000058de65901000000042a6cc2c100000002c6f32c8100000002c6ef2241000000000000000,0x4000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,63],⟨[0,1,2],[3,5]⟩⟩,[(40764,.vote 3 4),(17986,.vote 8 9),(282,.successor 6),(7683,.both 7 8),(12518,.nested 8 9),(20766,.late 3 10)],0x1000000141f2b39e100000012dff7cca100000011cd0c7fe10000000f7aedc5e10000000fd62bbc810000000d8c1e70810000000d32d5a5510000000bace34a110000000b07e59d110000000937b170710000000874699a71000000075fb56bf10000000587d139e1000000049bdd4c1100000001d7f450010000000625065a11000000049bcea87100000002c3d2a3f100000001d7e899e100000001d7efece1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,95],⟨[0,1,2],[3,5]⟩⟩,[(51923,.vote 3 4),(662,.vote 7 8),(8545,.vote 8 9),(7371,.both 7 8),(11793,.nested 8 9),(19706,.late 3 10)],0x100000012bebb00a1000000118fd2bce1000000108aeff2a10000000e5724e4a10000000f006378c10000000ccc986ac10000000c2d0fde210000000a5d7987110000000b5d64c9f100000008f4402b1100000007ac43b2b1000000064b5b75b1000000054e4ce161000000046bf279d100000001c4c91601000000060f0987f1000000048849741100000001c4bab56100000001c4c5b1e1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,127],⟨[0,1,2],[3,5]⟩⟩,[(64096,.vote 3 4),(7839,.vote 8 9),(3770,.both 7 8),(8550,.nested 8 9),(14171,.late 3 10),(1574,.slope 7 8)],0x10000000d6bfe6dc10000000c922ab6a10000000bd68eecc10000000a1b95d4810000000a382a4f8100000008a2bace81000000086a5a3af10000000708bfc8e1000000072000d62100000005d793dbe10000000578e367a1000000047c5886a100000003c4e2ab41000000032418e8510000000141a2de0100000002b37cb0e100000001419cef410000000141a44241000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,175],⟨[0,1,2],[3,5]⟩⟩,[(40544,.vote 3 4),(39451,.vote 6 7),(973,.late 3 9),(13012,.late 3 10),(6020,.slope 8 9)],0x10000000dd41d88010000000cfd25bca10000000c440055010000000923c5ef010000000923c5ef010000000793a8bc010000000793a8bc0100000006038b890100000004736e560100000002e351230100000002e3587601000000021b463301000000015333f001000000025820d001000000019015e0010000000320490c01000000025836c9010000000190248601000000000000000,0x20800000000000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,191],⟨[0,1,2],[3,5]⟩⟩,[(42994,.vote 3 4),(36466,.vote 6 7),(706,.late 3 9),(13458,.late 3 10),(6376,.slope 8 9)],0x10000000dd97e7c010000000cffc650810000000c444240010000000919c9c8010000000919c9c80100000007848d8c0100000007848d8c0100000005ef515001000000045a15140100000002c4d8d801000000038f76f60100000001fa3aba01000000012f9c9c01000000025fda5a0100000001953c3c01000000025fda5a0100000001953c3c01000000000000000,0x8000000000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,255],⟨[0,1,2],[3,5]⟩⟩,[(77732,.vote 3 4),(5208,.vote 6 7),(6813,.vote 8 9),(3881,.late 3 9),(6366,.late 3 10)],0x10000000b4bc016010000000aae3d8a610000000a2694d10100000007dc3e470100000007dc3e470100000006b713020100000006b71302010000000591e7bd010000000591e7bd01000000046cbc78010000000600f1080100000004dbc5c30100000003b69a7e01000000022265ee01000000016c43f40100000000de129601000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,383],⟨[0,1,2],[3,5]⟩⟩,[(54647,.vote 7 8),(89,.wait 7 8 7),(45264,.late 3 10)],0x1000000328c3018e10000002fd46b9ae10000002d7d2ca8e1000000286e2938e10000002870b513e10000002361b1a3e1000000235f62edc10000001e52eb58c10000001e553a0ee1000000194673c3c10000001940e1c40100000014346a2f010000000f27f29a010000000a292adf810000000a1e06e001000000000591ffc1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,511],⟨[0,1,2],[3,5]⟩⟩,[(72437,.vote 3 4),(3264,.successor 1),(24299,.late 3 10)],0x10000001a0fd92a010000001a0fe02ce100000017b608390100000013026657010000001302665701000000104b332601000000104b3326010000000d93fff5010000000d93fff5010000000adcccc4010000000d93fff5010000000adcccc40100000008259993010000000825999301000000056e666201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,175],⟨[0,1,2],[3,5]⟩⟩,[(18865,.vote 6 7),(769,.successor 4),(769,.successor 5),(20936,.both 6 7),(8395,.late 3 7),(50266,.late 3 9)],0x100000030ca1cef810000002d446a76a10000002a51cf438100000023e481c10100000023607fcf010000001d2a38f0810000002087756a0100000019cd26c5010000000fb58ffd810000000c587229010000001c0e1b1c81000000167447fc410000000b3c3e5c010000000a1786c88100000006ba61a101000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,0,1,7,7,15,31,47,191],⟨[0,1,2],[3,5]⟩⟩,[(19365,.vote 6 7),(758,.successor 5),(20635,.both 6 7),(8606,.late 3 7),(50635,.late 3 9)],0x1000000315f17fee10000002dd07b30810000002ac031f3e10000002441d38be100000024167407e10000001db8a22fd100000020d1e8eda10000001a48b2a4a10000000ff8adb3f10000000c88b44ee10000001f7f89336100000016bda858510000000b515ba20100000006dff7d7e1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,255],⟨[0,1,2],[3,5]⟩⟩,[(50548,.vote 6 7),(5049,.wait 1 2 1),(5049,.gap 6 7),(39354,.late 3 9)],0x100000024c313d70100000024c310e901000000217e0e7f010000001d182131010000001d1821310100000018b233e3010000001942a7de0100000014dcba90010000000fe65947010000000c10dff40100000013491129010000000e52afe00100000008cbda9c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,63,3],⟨[0,1,2],[5]⟩⟩,[(12441,.gap 6 7),(43651,.nested 7 8),(43909,.late 5 9)],0x100000025053e40a10000002537c001010000002187b840410000001b6741c3010000001b6741c3010000001546cb45c10000001546cb45c10000000f2654c8810000000e4454f2c10000000987cf108100000002e567ce01000000000ec34c0100000024bb6dc4a10000002145496a410000001b2c3493010000001b2c34930100000015131fbbc100000015131fbbc10000000efa0ae4810000000e1f6cb4c1000000096a48788100000002c7e13601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,63,5],⟨[0,1,2],[3]⟩⟩,[(9126,.gap 6 7),(44815,.nested 7 8),(46060,.late 3 9)],0x1000000267d903501000000263aa4d70100000022985168410000001c31fd2d010000001c31fd2d0100000015cba8f1c100000015cba8f1c10000000f6554b681000000106aef89c10000000b09b420810000000298ac400100000000473d4e0100000024d67251010000002157bd89410000001b1507f5010000001b1507f50100000014d25260c100000014d25260c10000000e8f9ccc810000000fb8d646c10000000a7b398481000000020a31a401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,63,7],⟨[0,1,2],[3,5]⟩⟩,[(8261,.gap 6 7),(44693,.nested 7 8),(47047,.late 3 9)],0x10000002770ec0301000000249dbf4f61000000236e90d1c10000001cecdef9010000001cecdef901000000166b2d2041000000166b2d20410000000fe97b47810000001146bbd9410000000bb1635f8100000002e61796010000000086b26c0100000021106debc10000001ad21549010000001ad21549010000001493bca6410000001493bca6410000000e556403810000000ff5fdcb410000000aa3fe878100000001d8b2be01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,63,15],⟨[0,1,2],[3,5]⟩⟩,[(28233,.vote 7 8),(13183,.wait 6 7 6),(22082,.nested 7 8),(36502,.late 3 9)],0x100000020619550510000001e307fce110000001c4d40ae51000000192169fcb100000017bcac66410000001469a9fde100000014ac6c5671000000101d873b110000000ce46ee38100000009ab541501000000080ec436d100000003391e78010000000dd97f58b10000000abe4e95e10000000b0110ee71000000080ebb0f1100000004d5a2b78100000003391725010000000339181a41000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,63,23],⟨[0,1,2],[3,5]⟩⟩,[(19120,.vote 3 4),(18052,.vote 7 8),(20943,.nested 3 4),(9308,.nested 7 8),(11635,.late 3 7),(20943,.late 3 9)],0x10000001882c9d341000000168e057c8100000015748534810000000e4dae23010000001a3914958100000010787af2010000000bb3eb91010000000d00ccda010000000a670a480100000007cd47b6010000000680666d010000000299c29201000000111eeb968100000008ab333c010000000680666d0100000003e6a3db010000000299c292010000000299c29201000000000000000,0x40000,6⟩,
  ⟨⟨[0,0,1,7,7,15,31,63,31],⟨[0,1,2],[3,5]⟩⟩,[(26781,.vote 3 4),(16803,.vote 7 8),(12906,.nested 3 4),(298,.successor 5),(8104,.both 6 7),(13204,.nested 7 8),(21904,.late 3 9)],0x1000000117e6a1c81000000102db896810000000f680c04010000000ad401bf0100000011e679de010000000c50b2c08100000008c01b850100000009b8f7af0100000007c72d0b8100000005d5605b0100000004dc84ff4100000001f1d16801000000067b3e888100000004dc6c2b0100000002eaa1878100000001f1bd8b0100000001f1cc3101000000000000000,0x100000,6⟩,
  ⟨⟨[0,0,1,7,7,15,31,63,47],⟨[0,1,2],[3,5]⟩⟩,[(57283,.vote 3 4),(13395,.vote 6 7),(9921,.vote 7 8),(3679,.both 6 7),(5886,.nested 7 8),(9835,.late 3 9)],0x100000009c4331ee1000000092d05d1c100000008aad16de100000006780e0be100000006780e0be1000000056668df11000000067fcd8a41000000054bcb4b2100000003242c74b100000002a5e2ab610000000234f0247100000000e1f6ae010000000368ee294100000002a5e7412100000000e1f54f6100000000e1fca261000000000000000,0x20048000000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,31,63,63],⟨[0,1,2],[3,5]⟩⟩,[(44298,.vote 3 4),(13652,.vote 6 7),(8296,.vote 7 8),(7857,.nested 3 4),(4911,.both 6 7),(7857,.nested 7 8),(13129,.late 3 9)],0x10000000b803bc1e10000000ab66c5f810000000a40ceafa100000006e12a28210000000ad4b8e5a10000000735730051000000067b1866010000000711e7942100000004318c2ff10000000388f417e100000002f229a571000000012daa90010000000388e7e421000000012d9ef7e1000000012da9f461000000000000000,0x400000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,31,63,95],⟨[0,1,2],[3,5]⟩⟩,[(67612,.vote 3 4),(10712,.nested 3 4),(10458,.late 3 8),(10965,.late 3 9),(254,.slope 7 8)],0x1000000109cb84a010000000f536b87610000000e846bcf0100000009e9a29a510000000fb0e7a3010000000a4dce520100000007eee81c0100000007eeef6f0100000007e2d7bb0100000005ea1ff7810000000397551f010000000264e36a0100000003976b18010000000264f21001000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,31,63,127],⟨[0,1,2],[3,5]⟩⟩,[(72354,.vote 3 4),(9215,.nested 3 4),(9215,.late 3 8),(9215,.late 3 9)],0x10000000e550912410000000d39bdf1010000000c87a8e38100000008a00328e10000000db274968100000009100f8c0100000006dd9f2c0100000006dd9f2c01000000073580bb0100000005263761010000000316ee0701000000020f495a01000000020f495a01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,31,63,191],⟨[0,1,2],[3,5]⟩⟩,[(21581,.vote 6 7),(10476,.nested 3 4),(21961,.wait 6 7 6),(45982,.late 3 9)],0x1000000278e67316100000024cb99542100000022b5c718610000001a7f7483e10000001fc432d5e100000017ee46c8c100000017d03574e1000000153f07b9c10000000d314b67010000000a820c5801000000138f0025b10000000a471c7401000000055e7d43c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,63,255],⟨[0,1,2],[3,5]⟩⟩,[(71968,.vote 3 4),(2722,.both 1 2),(2522,.nested 3 4),(2522,.gap 6 7),(20266,.late 3 9)],0x1000000130b9a0ec1000000130b984101000000116a21bd010000000cccdb00010000000e1b2c73010000000b22f8a2010000000ac2c3ba01000000090f4278010000000836cb6e01000000063b227e01000000075bc136010000000487a13c01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,0,1,7,7,15,31,95],⟨[0,1,2],[3,5]⟩⟩,[(48912,.vote 3 4),(2987,.vote 5 6),(4632,.successor 4),(12946,.both 5 6),(8313,.successor 6),(22210,.late 3 8)],0x1000000114850f7410000000ff2eb50810000000f5167d9410000000c6cac63e10000000bb1c728810000000adf26b6c100000006365096a100000004a8c3224100000007c4051011000000031b315601000000031b391d41000000000000000,0x2000,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,127],⟨[0,1,2],[3,5]⟩⟩,[(74093,.vote 3 4),(2764,.both 1 2),(2561,.nested 3 4),(20581,.late 3 8)],0x1000000110a96ef41000000110a8c0e610000000f629ce9810000000ad52ba4010000000c37500a8100000009334efc0100000008a0c4560100000006e67b3d0100000006e67b3d010000000499a77e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,3],⟨[0,1,2],[5]⟩⟩,[(39947,.vote 6 7),(11031,.wait 4 5 4),(18478,.nested 6 7),(30544,.late 5 8)],0x10000001815efe4b100000018e31bddb1000000161b01955100000012b97fe9e10000000eb7c457010000000c0554a18100000010911fae910000000a8e7e610100000006be08c45100000002b26c0c010000000ca7139fa10000000c055b56410000000aa23bc5e100000006a0803301000000054746838100000009d31190910000000529a6490100000002b267c441000000000000000,0x20000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,5],⟨[0,1,2],[3]⟩⟩,[(27314,.vote 6 7),(13352,.wait 4 5 4),(22365,.nested 6 7),(36969,.late 3 8)],0x10000001e1f4938510000001d26f51d710000001ac164b21100000016a9d5cbc100000011d04533010000000e8c9d9641000000140d4b8d610000000cc6f6f18100000008292619810000000343a5c8010000000f5066b9e10000000e8ca932810000000cdee473c1000000080553db0100000006637f22410000000be42d1961000000063fab61810000000343abe601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,7],⟨[0,1,2],[3,5]⟩⟩,[(13523,.vote 6 7),(15885,.wait 4 5 4),(26608,.nested 6 7),(43983,.late 3 8)],0x1000000219dd085910000001ef9bcd6f10000001d9c654af10000001af699b7210000001531803901000000114f4b9f0100000017db3648710000000f33903c0100000009b583bdf100000003e2349a01000000114f4bcfc10000000f4ffbe921000000098ae26b010000000799c81e010000000e25b2c771000000076f27080100000003e234cac1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,47,15],⟨[0,1,2],[3,5]⟩⟩,[(6797,.vote 4 5),(19325,.vote 6 7),(14789,.both 4 5),(6851,.successor 5),(18181,.nested 6 7),(34057,.late 3 8)],0x10000001a7e02f1a1000000187282a74100000016cebb63b100000017fe400cc10000000ef3c6d3910000000e31a9c56100000011be1b14810000000aa540cb8100000008df145421000000038c6e98010000000c6b673d21000000055295496100000008df069881000000038c639b81000000038c6e7821000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,23],⟨[0,1,2],[3,5]⟩⟩,[(36888,.vote 3 4),(40983,.vote 4 5),(12737,.vote 6 7),(4696,.late 3 7),(4696,.late 3 8)],0x100000009725d900100000008e1ff7e010000000865a88001000000064c3e6001000000053f8950010000000432d4400100000003ac79b80100000003261f300100000001930f9801000000010cb5100100000002196a200100000001930f9801000000010cb51001000000000000000,0x800000,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,31,3],⟨[0,1,2],[5]⟩⟩,[(1390,.vote 6 7),(38208,.vote 6 8),(418,.successor 4),(418,.successor 5),(11375,.both 6 7),(18199,.nested 7 8),(29992,.late 5 9)],0x10000001a853994f10000001b4de721710000001881f40cb100000014a5b4b77100000014ad95c6a100000011012cfe9100000010b18acb610000000d6993839100000008c9351e810000000696ead0910000000a8b348d3100000007e867fc6100000002a2cd06010000000edf0810410000000e2d290b010000000ba7a3f3610000000b73c831a10000000918c5ec9100000008f0fb281100000006d292f49100000003f41886f100000002a2bba0e100000003f433fe3100000002a2cdf061000000000000000,0x240000800000,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,31,5],⟨[0,1,2],[3]⟩⟩,[(36184,.vote 6 8),(200,.successor 4),(200,.successor 5),(5439,.both 6 7),(6654,.nested 6 8),(15356,.nested 7 8),(35967,.late 3 9)],0x1000000206e4cfe410000001f804bc4a10000001d0c6d2cc1000000186fa76cf1000000184d5e14a100000013c1cc0e5100000013c1c056a10000000f98fd31b10000000a65f9014100000007cc7a04f10000000c7a7445b1000000095bd5fb61000000031ea03e0100000011767aada10000001091ec34c10000000d848113210000000d622d3ba10000000a65eb54510000000a65e8e35100000007cc6c96b100000004add8ae31000000031e8e2c6100000004ade3aab1000000031e957f61000000000000000,0x4000,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,31,7],⟨[0,1,2],[3,5]⟩⟩,[(24090,.vote 6 8),(226,.successor 4),(6146,.both 6 7),(8397,.nested 6 8),(18050,.nested 7 8),(43090,.late 3 9)],0x100000026d2397761000000243bdfcaa100000022c50a0ea10000001d30984b610000001d1b095b4100000017a072b7a100000017a9131bc100000012b9cd5ac10000000c66566e01000000094cbec8510000000eee23e0e10000000b42c400c100000003b851f20100000013e6a10001000000103417c4810000001015ea8c410000000c777ce1a10000000c8d0bae21000000096d007dc100000005946df62100000003b846ae4100000005a15703e100000003d2201cc1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,47,31,15],⟨[0,1,2],[3,5]⟩⟩,[(20284,.vote 6 7),(28638,.vote 7 8),(138,.successor 4),(138,.successor 5),(3745,.both 6 7),(12923,.nested 7 8),(8665,.late 3 7),(25470,.late 3 9)],0x10000001f175f98e10000001d0aac5f410000001b4ab621e100000017d688a521000000186ceabc11000000150882c72100000013a192cbb100000010d3925de10000000b37bcd9910000000869c74c2100000009593a16c10000000702e1940100000002cdf1f2010000000c9ec0dd210000000b37b3f82100000009d0c3fcb10000000869bc87e10000000434dffc9100000002cde368210000000434fb73d100000002cdf5b7a1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,47,31,23],⟨[0,1,2],[3,5]⟩⟩,[(28469,.vote 6 7),(17823,.vote 7 8),(378,.successor 5),(10299,.both 6 7),(16176,.nested 7 8),(26854,.late 3 9)],0x100000017906fdae100000015f3a7caa100000014902348e1000000119aa744e10000001539f754b100000011e6706fa10000000e8f914bd10000000e51ff0fa1000000087948bdf10000000728ffb3e100000007f499664100000005f77f9bd100000002630004010000000badf744b1000000098bf061a10000000728ff03a10000000262ffabe100000003947133f10000000262ffabe1000000000000000,0x1300000,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,31,31],⟨[0,1,2],[3,5]⟩⟩,[(7662,.vote 4 5),(30352,.vote 6 7),(16697,.vote 7 8),(319,.successor 5),(8685,.both 6 7),(13640,.nested 7 8),(22644,.late 3 9)],0x100000016704bc22100000015143a4aa100000013e87226210000001169b8f7210000001122e9d5d10000000f1803a2610000000c471efbb10000000c13392961000000072525d29100000006099a092100000006b563d4c100000005080eb0e10000000203368801000000080cc4c661000000060995916100000002032cf9210000000304d4579100000002033b9f21000000000000000,0x130000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,31,47],⟨[0,1,2],[3,5]⟩⟩,[(26005,.vote 4 5),(26165,.vote 6 7),(7555,.vote 7 8),(10069,.wait 4 5 4),(10069,.late 3 7),(10069,.late 3 8),(10069,.late 3 9)],0x10000001b1cdaed61000000194c889cc100000017d7a5c5c100000015977ea7c100000010e12561010000000ea0fe43010000001364da4c710000000d80eab4010000000b76cea0c100000006c0755a0100000005a061cb0100000005a061cb010000000240271e010000000b8451637100000006c0755a0100000005d66cd5c10000000240271e010000000240271e01000000000000000,0x80000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,0,1,7,7,15,47,31,63],⟨[0,1,2],[3,5]⟩⟩,[(41585,.vote 4 5),(23172,.vote 6 7),(9556,.vote 7 8),(6306,.both 7 8),(6770,.late 3 7),(12612,.late 3 9)],0x100000013db8194a100000012b194466100000011b0fb92a10000000f93b846410000000d5bef8ea10000000b3eac42410000000a2d6b0a81000000091426404100000005d85f0681000000048a0f65c1000000053144427100000003c86b7c1100000001835a7741000000048a16da8100000001835a7741000000018361ec01000000000000000,0x2100000,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,31,111],⟨[0,1,2],[3,5]⟩⟩,[(40344,.vote 4 5),(35308,.vote 6 7),(7811,.vote 7 8),(8269,.late 3 8),(8269,.late 3 9)],0x1000000127b8f4c01000000117d594c4100000010a2675e010000000ec93f70010000000cf01782010000000b16ef94010000000aefa01a01000000093dc7a60100000007649fb801000000058b77ca0100000003b24fdc0100000002c5bbe50100000001d927ee0100000002c5bbe50100000001d927ee01000000000000000,0x2000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,31,127],⟨[0,1,2],[3,5]⟩⟩,[(1069,.vote 3 4),(36330,.vote 4 5),(38590,.vote 6 7),(11861,.vote 7 8),(6075,.late 3 8),(6075,.late 3 9)],0x10000000dc204f6810000000d074200410000000c6667b4810000000adcea100100000009814cce010000000825af8c010000000825af8c0100000006ca124a01000000056e7508010000000412d7c60100000002b73a840100000002096be301000000015b9d4201000000015b9d4201000000000000000,0x1010000000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,31,159],⟨[0,1,2],[3,5]⟩⟩,[(21165,.vote 6 7),(273,.successor 4),(273,.successor 5),(7423,.both 6 7),(28009,.late 3 7),(42856,.late 3 9)],0x1000000388323c0610000003441d9d301000000309f7c806100000028b405bd610000002c82a6e6f100000024b66b302100000020b8ecf4910000001cbb55672100000010c2c762310000000cc535d4610000001cfff2ab4100000015f3175ff100000009943d70010000000bf892b13100000007fb087661000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,47,31,191],⟨[0,1,2],[3,5]⟩⟩,[(20223,.vote 6 7),(7614,.both 6 7),(28188,.late 3 7),(43415,.late 3 9),(560,.slope 4 5)],0x100000038ddcec3c100000034912cc3a100000030dd3abac100000028dca6b1c10000002cfcf758e1000000251c6bb841000000214c36e1210000001d3be2cf41000000110afdfe610000000cfaaf5bc10000001ef46e5f11000000164a11b47100000009b439ea010000000820a10cc1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,47,31,255],⟨[0,1,2],[3,5]⟩⟩,[(34984,.vote 6 7),(7699,.gap 6 7),(28659,.late 3 9),(28659,.late 5 9)],0x1000000355997cee1000000355997cee100000030aa3d15010000002a425b83010000002b1ea0ac0100000024b6bf1a01000000235d758c010000001e4edd8801000000170ab6cd01000000117f1a64010000001c3455c30100000014f02f08010000000ccfc32401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,47,47],⟨[0,1,2],[3,5]⟩⟩,[(30439,.vote 4 5),(19972,.vote 6 7),(14295,.wait 4 5 4),(5363,.nested 6 7),(8931,.late 3 7),(20999,.late 3 8)],0x1000000166a99b261000000149e8964a10000001338a8a98100000011795680810000000c3b5343410000000a7c011a4100000011796597f10000000a7c06988100000008bcbd0f51000000037eb2f80100000008bca62bf1000000037ea0a881000000037eb11441000000000000000,0x10000,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,63,3],⟨[0,1,2],[5]⟩⟩,[(1326,.height 6),(35080,.vote 7 8),(757,.wait 4 5 4),(11262,.both 6 7),(19080,.nested 7 8),(32496,.late 5 9)],0x10000001dea55f0510000001ecce68e510000001b8fbf6bb1000000173a427ca1000000172e3a242100000012f3c2532100000012fde0d6810000000efe5049e10000000bfeac112100000008fefec0c1000000077f2824f100000002ffab7001000000106bd278510000000f9111abb10000000cbb6a74a10000000caf621c2100000009f4c0032100000009fede8681000000077f23b1e1000000047f7f792100000002ffa7e0c100000002ffa7e0c1000000000000000,0x3000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,47,63,5],⟨[0,1,2],[3]⟩⟩,[(30736,.vote 7 8),(577,.wait 4 5 4),(8585,.both 6 7),(18939,.nested 7 8),(6504,.late 3 7),(34659,.late 3 9)],0x100000024a6ca2eb1000000233cfc0e1100000020961e1dd10000001b67e72e610000001b7e2b7d91000000166d8867510000001640d9bd5100000011918284b10000000e0e0208d10000000a8a809d2100000008c8c38c410000000383817001000000136d3596110000001288185dd10000000f1ba226610000000f31e675910000000be30417510000000bb6556d5100000008c8beecb100000005453e70d100000003837dbd2100000003838166a1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,63,7],⟨[0,1,2],[3,5]⟩⟩,[(8025,.gap 6 7),(44812,.nested 7 8),(47162,.late 3 9)],0x1000000277a1b160100000024a529da4100000023754f81010000001cef797a010000001cef797a010000001669a373010000001669a373010000000fe3cd6c0100000011672f58010000000bc6f22c0100000002d8215e01000000008677d40100000021183447010000001ad59a2a010000001ad59a2a010000001493000d010000001493000d010000000e5065f001000000101703c6010000000aba02840100000001cb31b601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,47,63,15],⟨[0,1,2],[3,5]⟩⟩,[(19575,.vote 7 8),(6832,.wait 4 5 4),(13955,.both 6 7),(22328,.nested 7 8),(37309,.late 3 9)],0x100000021605451c10000001f22d737e10000001d473eb4c10000001a5125c261000000168fce865100000013c78e195100000016e3649f9100000010be0df3310000000ed5c2df710000000a0ba438e1000000085f06f9910000000359383e010000000e98e0e96100000009bbe55f510000000cd7bbe591000000085f0158310000000676b64471000000035933bce1000000035933bce1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,63,23],⟨[0,1,2],[3,5]⟩⟩,[(12680,.vote 4 5),(18279,.vote 6 7),(22102,.vote 7 8),(8901,.both 6 7),(14241,.nested 7 8),(23797,.late 3 9)],0x100000018fc0f7f21000000178e44e841000000165339102100000013e77923e100000012c88854c10000000fb9d5d9010000000d110519f10000000cd092b7610000000799e8e1d100000006684f0ba10000000556f0f4210000000222cc78010000000a3d5674c100000008400a350100000006682d4f610000000222b61ba10000000222c11821000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,47,63,31],⟨[0,1,2],[3,5]⟩⟩,[(19917,.vote 4 5),(19541,.vote 6 7),(17529,.vote 7 8),(8157,.both 6 7),(13051,.nested 7 8),(21807,.late 3 9)],0x100000017cb689241000000167c34bfa1000000155b8155410000001348f33081000000107bb2db410000000e6924b6810000000bf93985f10000000bbe32b26100000006f71cbad100000005df1565a100000004e4982ce100000001f505b801000000078f90b28100000005df218a6100000001f509f5a100000001f50d9f21000000000000000,0x2000,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,63,47],⟨[0,1,2],[3,5]⟩⟩,[(20239,.vote 4 5),(1734,.vote 7 8),(26009,.wait 4 5 4),(11560,.nested 7 8),(14449,.late 3 7),(26009,.late 3 9)],0x10000001ca94fe2e10000001a3b6b492100000018699921c100000016cc357ec10000000ed2f9ac010000000d359609010000001b2ae198010000000ed300ff01000000129267b561000000085d6ec9810000000812f22f01000000033ac74601000000122f2f51610000000813047e810000000b341911c1000000033ad5ec01000000033ac74601000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,0,1,7,7,15,47,63,63],⟨[0,1,2],[3,5]⟩⟩,[(18532,.vote 4 5),(21223,.vote 6 7),(9096,.vote 7 8),(17050,.gap 4 5),(7578,.nested 7 8),(9472,.late 3 7),(17050,.late 3 9)],0x1000000159865c6810000001400b826c100000012a198d881000000119299d8810000000cb3fefc810000000ba4fffc810000001395854dc10000000cb402a6010000000bdb376181000000065a015301000000054afb0001000000021dfe0001000000065a08a601000000021e055301000000021dfe0001000000000000000,0x100000,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,63,111],⟨[0,1,2],[3,5]⟩⟩,[(34179,.vote 4 5),(21020,.wait 4 5 4),(18257,.late 3 8),(23782,.late 3 9),(2762,.slope 7 8)],0x10000001fcf6f4e810000001d493d60e10000001b5519760100000018fbbdb501000000117ec9d3010000000f256e12010000001a47fddc010000000f2575650100000014a098d7810000000af94f5981000000070c293c0100000004b2c628010000000c2fab640100000004b2b78201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,63,127],⟨[0,1,2],[3,5]⟩⟩,[(60112,.vote 4 5),(6085,.gap 4 5),(16902,.late 3 8),(16902,.late 3 9)],0x10000001d7138cf010000001b699c168100000019aa14eb01000000169108e601000000121bcd23010000000f02c11e0100000012413d9c010000000c97ccf8010000000e952d5c010000000971d9ba0100000005aab5d60100000003c723e40100000003c723e401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,63,191],⟨[0,1,2],[3,5]⟩⟩,[(16779,.vote 6 7),(7861,.wait 4 5 4),(16019,.both 6 7),(7421,.successor 7),(13652,.late 3 7),(38269,.late 3 9)],0x10000002c0f8b00c100000028f172d36100000026572ad7210000002074997ac100000020029659c10000001b160545c10000001b949f4fd100000018220beca10000000dca4e34310000000a57ba4ee1000000113cdec29100000006e523000100000006e528cee1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,47,63,255],⟨[0,1,2],[3,5]⟩⟩,[(49466,.vote 4 5),(4682,.wait 1 2 1),(4682,.wait 4 5 4),(4682,.gap 6 7),(36489,.late 3 9)],0x100000022226d63c100000022227c2ee10000001f26f08b810000001b98ef1e8100000016e5e488010000001357e31b0100000015605dc8c1000000104fd5ac010000000fe302db810000000b2ff845010000000d47c83d010000000827ead601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,111],⟨[0,1,2],[3,5]⟩⟩,[(20007,.vote 4 5),(25856,.wait 4 5 4),(54137,.late 3 8)],0x1000000280120380100000024c0f7f3a10000002239a45d010000001f1084220100000015951f2701000000126bfeec010000001faa99a30100000012269db10100000017070403810000000c19be7601000000065244c001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,127],⟨[0,1,2],[3,5]⟩⟩,[(55332,.vote 4 5),(5289,.wait 4 5 4),(19689,.late 3 8),(19689,.late 5 8)],0x1000000204e7f8b81000000204e7f8b810000001d24b96ec100000019556e23c1000000143b1c0d01000000106bd0c20100000013383cd6b10000000d33d742010000000e7ede0dc100000008cd3a2c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,3],⟨[0,1,2],[5]⟩⟩,[(49851,.nested 6 7),(50149,.late 5 8)],0x1000000270a36e6a10000002743f25701000000230dbc00410000001c0e65d9010000001c0e65d901000000150f0fb1c1000000150f0fb1c10000000e0fb98a8100000000110d3c0100000026c601f6a100000022d20dae410000001bdb3e25010000001bdb3e250100000014e46e9bc100000014e46e9bc10000000ded9f1281000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,5],⟨[0,1,2],[3]⟩⟩,[(49311,.nested 6 7),(50689,.late 3 8)],0x100000027cefe0b0100000027853c2221000000238577db410000001c7a8b65010000001c7a8b6501000000156f9eeec1000000156f9eeec10000000e64b27881000000004ed98c010000002649d5f22100000022717e71410000001b8dfec1010000001b8dfec10100000014aa7f10c100000014aa7f10c10000000dc6ff6081000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,7],⟨[0,1,2],[3,5]⟩⟩,[(48698,.nested 6 7),(51302,.late 3 8)],0x1000000286cd5c20100000025584161c1000000240d6363810000001cf54f9e010000001cf54f9e0100000015dd3bd88100000015dd3bd8810000000ec528130100000000950088010000002203e187810000001b364e06010000001b364e06010000001468ba84810000001468ba84810000000d9b270301000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,15],⟨[0,1,2],[3,5]⟩⟩,[(52103,.vote 6 7),(14738,.nested 6 7),(33160,.late 3 8)],0x10000001b7382f8010000001975cc6d0100000017becbe0010000001496a23a0100000013c3ce0f010000001078810c810000001078810c810000000c5a5fdf01000000041e1d8401000000083c49ae01000000062d374281000000062d374281000000041e24d701000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,23],⟨[0,1,2],[3,5]⟩⟩,[(35606,.vote 3 4),(20113,.vote 6 7),(10419,.nested 3 4),(10419,.nested 6 7),(23443,.late 3 8)],0x10000001256fb488100000010eea1b4610000001002cb61c10000000aeaa2f0e100000011776483810000000ba4ef81c100000008bbb5eb4100000008bbb4168100000002e93d400100000008bbacc381000000045dd661c100000002e9399681000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,31,3],⟨[0,1,2],[5]⟩⟩,[(7415,.vote 7 8),(33279,.nested 6 7),(29501,.nested 7 8),(29804,.late 5 9)],0x100000019a157c44100000019c5745d410000001743c34b0100000012f4626361000000136b6639010000001031b8ee810000000e55a998010000000b1bfc4d8100000000f0830b810000000e1dcb39c1000000096ef9a4810000000011567a01000000194aa7624100000016f5be260100000012af087b6100000013260c51010000000ff50a43810000000e18faed010000000ae7f8df8100000000cdd617810000000df27308c1000000094c4cb081000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,31,5],⟨[0,1,2],[3]⟩⟩,[(34250,.nested 6 7),(32696,.nested 7 8),(33054,.late 3 9)],0x10000001d0d98a8810000001ce53b8f410000001a45c61881000000158166ef4100000015fbe3bf010000001255527a81000000106b5f3b810000000cc4cdf70100000001a3c4f0010000000e8dd6b28100000009bab8830100000000147c24010000001c7ecedb4100000019e9977681000000152f765f4100000015a9f32f01000000120d9ffc810000001023acbd810000000c87598b01000000017acca8010000000e5aa058810000000991c03b01000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,0,1,7,7,15,63,31,7],⟨[0,1,2],[3,5]⟩⟩,[(33086,.nested 6 7),(32514,.nested 7 8),(34401,.late 3 9)],0x10000001ec64eec810000001cb584f9210000001bd6a5630100000016ee6cfac10000001764c01e0100000013909f080100000011b7527b010000000de33165010000000288561f010000000eebae22810000000a1671f501000000006bf99a0100000019f0c22e01000000153e8692c100000015b4d9b6010000001216b56d01000000103d68e0010000000c9f44970100000001b062eb010000000dddbe2181000000093e7ec101000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,31,15],⟨[0,1,2],[3,5]⟩⟩,[(9068,.vote 6 7),(19341,.vote 6 8),(1035,.vote 7 8),(12061,.nested 6 7),(21710,.nested 7 8),(36786,.late 3 9)],0x100000023113fbc4100000020dbccab810000001ef4cb06410000001ba304f4c10000001a89563d01000000175e6e134100000016bff58861000000125e7cf9a10000000899179d410000000d7aa4de410000000a1bfb3181000000035ea7d8010000000fd7b980c10000000d42768b410000000ca3fe006100000009f1d95da1000000035eaf2b01000000050e014241000000035eab8181000000000000000,0x8,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,31,23],⟨[0,1,2],[3,5]⟩⟩,[(14363,.vote 6 7),(9552,.vote 6 8),(9079,.vote 7 8),(11454,.nested 6 7),(20617,.nested 7 8),(34935,.late 3 9)],0x100000022385b0fe1000000201f5bca410000001e50db7ae10000001a055005410000001ba3913701000000177a87adc1000000156ad335e10000001268b762210000000985c7f5e10000000ccd1653810000000999d1a90100000003334854010000000f5c603b810000000cccfadc410000000999bbb00100000003333d578100000004cce181810000000333410101000000000000000,0x8,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,31,31],⟨[0,1,2],[3,5]⟩⟩,[(20291,.vote 6 7),(15022,.vote 7 8),(11058,.nested 6 7),(19904,.nested 7 8),(33726,.late 3 9)],0x10000002153403e810000001f4cd675410000001d8e57a48100000019a48630410000001a1340bf01000000172bcd42810000001570e3078100000012896f8b010000000944b41c010000000a4c63c58100000007b949e9c10000000316e6b4010000000c5ba5cc810000000944bb6f010000000316e6b40100000004a2650a810000000316ee0701000000000000000,0x8,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,31,47],⟨[0,1,2],[3,5]⟩⟩,[(39100,.vote 6 7),(20186,.vote 7 8),(8927,.nested 6 7),(636,.both 7 8),(19402,.late 3 8),(11748,.late 3 9)],0x10000001ccd2697810000001aee5584410000001951f12d8100000015cc1775a100000015ec045f4100000012b1ff294100000012324b82c10000000ef6efec01000000077b77ee8100000008b81b0601000000063c458e81000000027e823181000000097783d581000000077b695781000000027e738b81000000027e824081000000000000000,0x180000,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,31,63],⟨[0,1,2],[3,5]⟩⟩,[(35476,.vote 6 7),(15999,.vote 7 8),(8817,.nested 6 7),(10373,.both 7 8),(8704,.late 3 8),(20632,.late 3 9)],0x10000001bb324292100000019f0354821000000186bd4e1210000001516602e210000001540d06f11000000124e61a8e100000011a4a0a5410000000ec801f82100000007640232610000000873a25e3100000006289d42810000000276a6842100000007640e6bc10000000276b52a210000000276a41781000000000000000,0x10000,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,31,127],⟨[0,1,2],[3,5]⟩⟩,[(43107,.vote 3 4),(27527,.vote 6 7),(11346,.vote 7 8),(6007,.nested 3 4),(6007,.late 3 8),(6007,.late 3 9)],0x10000000b949d0a410000000adbf13f010000000a67db058100000007b868b1810000000b13b79a81000000080e56fc0100000006b69dd20100000006b69dd20100000004072b7e0100000002af725401000000020395bf010000000157b92a010000000157b92a01000000000000000,0x4000000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,63,31,159],⟨[0,1,2],[3,5]⟩⟩,[(20102,.nested 6 7),(10051,.successor 7),(17334,.late 3 7),(52513,.late 3 9)],0x10000003e8605fe010000003a5461f46100000036b7af49010000002eafd598a10000002f3f9d0d0100000029209ded8100000025c1effb010000001fa2f0db810000000e3c8aee010000001fa2ee6a8100000017ba33ba41000000097db1f4010000000e3c7ff181000000097daaa101000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,31,191],⟨[0,1,2],[3,5]⟩⟩,[(18077,.nested 6 7),(9038,.successor 7),(20625,.late 3 7),(52260,.late 3 9)],0x100000040ee2a78610000003c8dd3b98100000038c8e8c9610000003053ed4991000000312336cf010000002a81d563c100000026d53111810000002033cfa6410000000e7db7800100000021d01074210000001826e72e6100000009a92ec40100000009a923c781000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,31,255],⟨[0,1,2],[3,5]⟩⟩,[(25213,.vote 6 7),(8856,.nested 6 7),(32965,.late 3 9),(32965,.late 5 9)],0x10000003ec49047210000003ec4904721000000396101be0100000031f82d5d010000003217d946010000002af8eb5a01000000297066bb81000000225178cf81000000142012aa01000000212f3c460100000018943f6e010000000ebc8b7c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,47,3],⟨[0,1,2],[5]⟩⟩,[(1954,.vote 7 8),(33183,.nested 6 7),(32295,.nested 7 8),(32568,.late 5 9)],0x10000001c42e0a8010000001c6981d28100000019acb893c1000000154982286100000014d2d636c100000010481125810000001222c0ec010000000caaa3f78100000001ba6a0e810000000e0f33dfc10000000964acec81000000000f9f06010000001bf4c58a0100000019666cf8c1000000150b06106100000014945a1ec1000000101164908100000011ec1457010000000c7bc6e581000000019b2c02810000000de82650c100000009456ee081000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,47,5],⟨[0,1,2],[3]⟩⟩,[(33075,.nested 6 7),(32939,.nested 7 8),(33986,.late 3 9)],0x10000001dfb2334810000001dc7ec86410000001b1a636ac10000001689df18e100000016139607c1000000115ba405810000001334c84a010000000d9044258100000002473bdc810000000e72564ac100000009b5872a81000000003be8ea010000001c9c5ff4410000001a0ccb4dc1000000159a3b70e10000001523f25fc10000001089f4d28100000012631917010000000cdc89678100000001cf6a08810000000ddc9001c1000000093db55681000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,47,7],⟨[0,1,2],[3,5]⟩⟩,[(33201,.nested 6 7),(32473,.nested 7 8),(34326,.late 3 9)],0x10000001e5d1201810000001c4d6f2f410000001b6f42b64100000016d87fe1a10000001661c3754100000011a36c7c81000000137e5e2e010000000dd28e5c81000000027aeeb9810000000ef32796410000000a1ac79381000000006a078e01000000199220b741000000153061a9a100000014b9a53d410000001030520b81000000120b43bd010000000c9477b28100000001a6df9d810000000dea14b3410000000946b87781000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,47,15],⟨[0,1,2],[3,5]⟩⟩,[(8698,.vote 6 7),(21595,.vote 6 8),(8287,.nested 6 7),(19634,.nested 7 8),(5897,.late 3 7),(35889,.late 3 9)],0x10000002683506001000000240102044100000021d7ce92010000001de5c5d8410000001cbbb36321000000189ca082a100000018f49376c1000000139ff5ba6100000009155508c10000000e8889e2c10000000ae6660a8100000003a21e5a01000000112e5b9d410000000db64574a10000000e0e3868c10000000a8aa9d96100000003a225ad0100000005733e01c100000003a2295681000000000000000,0x8,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,0,1,7,7,15,63,47,23],⟨[0,1,2],[3,5]⟩⟩,[(19752,.vote 6 7),(26507,.vote 7 8),(8547,.nested 6 7),(17914,.both 7 8),(27281,.late 3 9)],0x10000001a4425dd8100000018a0cd88210000001737a1da810000001428bfa181000000145585e8a10000001123564081000000119d9a4d010000000e53f443c10000000729f99cc100000008104dbe9100000005f8514f7100000002635334410000000ac83917a100000008c7b309a10000000729faa70100000002635334410000000263543e81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,47,31],⟨[0,1,2],[3,5]⟩⟩,[(28435,.vote 6 7),(20639,.vote 7 8),(8099,.nested 6 7),(16975,.both 7 8),(25852,.late 3 9)],0x100000018d8126fb1000000174ab14d3100000015f470bbb1000000131a76a61100000012fd7fcaf1000000103d903e2100000010b16baaa10000000d93dc406100000006c9f4cf2100000007a43300a100000005a84781910000000243567c610000000851e18ad100000006c9d8cb41000000024347d6610000000243491e81000000000000000,0x80000,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,47,47],⟨[0,1,2],[3,5]⟩⟩,[(11108,.vote 6 7),(10033,.vote 7 8),(26286,.wait 4 5 4),(11683,.nested 7 8),(14604,.late 3 7),(26286,.late 3 9)],0x1000000202af9b3210000001db67127610000001bdfa52f610000001a3dd24b61000000122ed0fee1000000108cfe1ae10000001ea7397f01000000122ec7d72100000009cad062810000001260c8c64100000008290c24810000000343972201000000137bbc60c100000009caea05010000000343a21e810000000b52a714810000000343a5c801000000000000000,0x400,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,47,63],⟨[0,1,2],[3,5]⟩⟩,[(6523,.vote 4 5),(28058,.vote 6 7),(13340,.vote 7 8),(17360,.gap 4 5),(7715,.nested 6 7),(17360,.late 3 8),(9644,.late 3 9)],0x100000015fcdaf041000000145dc49dc100000012f843bc4100000011e458f8410000000cef1554410000000bdb2a9041000000140c397cc10000000cef1ad28100000006778f3e010000000b6cbdd36100000005639140210000000227d5880100000006779a3a810000000227e42e010000000227d1de81000000000000000,0x2000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,47,127],⟨[0,1,2],[3,5]⟩⟩,[(18138,.vote 3 4),(41591,.vote 4 5),(21053,.vote 6 7),(9044,.vote 7 8),(5087,.late 3 8),(5087,.late 3 9)],0x10000000c81e29e010000000be57f54c10000000b5ece04010000000918a4d00100000007f590360100000006d27b9c0100000006d27b9c0100000005af67020100000003693dce01000000024629340100000001b49ee7010000000123149a010000000123149a01000000000000000,0x408200000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,47,175],⟨[0,1,2],[3,5]⟩⟩,[(22676,.nested 6 7),(11338,.successor 7),(13151,.late 3 7),(52835,.late 3 9)],0x10000003b770b9c010000003780c0d54100000034172bb6010000002d0863e7510000002bc4038a01000000246423a4010000002831472d010000001eead6bb010000000de9b751010000001eead1d90100000017301f378100000009467a36010000000de9a1580100000009466b9001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,47,191],⟨[0,1,2],[3,5]⟩⟩,[(21652,.nested 6 7),(10826,.successor 7),(14816,.late 3 7),(52706,.late 3 9)],0x10000003cae8b0a2100000038a0a403610000003522b924210000002e015456810000002c7b19a80100000024ef47c20100000029303fa3010000001f340fd9010000000e0a96d80100000020c3799a8100000017670db781000000095c649001000000095c733601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,47,255],⟨[0,1,2],[3,5]⟩⟩,[(31697,.vote 6 7),(8088,.nested 6 7),(30108,.late 3 9),(30108,.late 5 9)],0x10000003940ad31810000003940ad31810000003454aec8010000002da387e3010000002d869b1a0100000026cbcff201000000273f831601000000204ade5c01000000126194e8010000001e4eec2e010000001672e12c010000000d75965001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,3],⟨[0,1,2],[5]⟩⟩,[(2395,.vote 7 8),(33506,.nested 6 7),(31902,.nested 7 8),(32198,.late 5 9)],0x10000001b7f6bb5410000001ba5fc1c8100000018f0f93901000000147399b881000000147399b8810000000ff63a38010000000ff63a38010000000c68820901000000018e746501000000097e690f010000000010eff0010000001b2abc054100000018a4c18101000000142fd9f881000000142fd9f8810000000fbaf270010000000fbaf270010000000c35b23901000000016c948501000000095c892f01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,5],⟨[0,1,2],[3]⟩⟩,[(33465,.nested 6 7),(32766,.nested 7 8),(33769,.late 3 9)],0x10000001d5d2509c10000001d2acab8610000001a815dd54100000015d0ddf3c100000015d0ddf3c100000011205e124100000011205e12410000000d5f3a6f81000000021f822f0100000009cc63378100000000396462010000001c0bd4ce61000000197f1a1c4100000014eb4c6bc100000014eb4c6bc100000010577ebb4100000010577ebb410000000cb30d498100000001acb96b0100000009599a7381000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,7],⟨[0,1,2],[3,5]⟩⟩,[(33597,.nested 6 7),(32302,.nested 7 8),(34101,.late 3 9)],0x10000001dbc28c4c10000001baffb55e10000001ad3905041000000161ce266c1000000161ce266c10000001166347d410000001166347d410000000d9fd485810000000251dccf010000000a30ec85810000000066f08a01000000190455e3410000001481203ec10000001481203ec10000000ffdea9a410000000ffdea9a410000000c6b02e7810000000183fbbb0100000009630b7181000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,15],⟨[0,1,2],[3,5]⟩⟩,[(2977,.vote 6 7),(21846,.vote 6 8),(12851,.nested 6 7),(23131,.nested 7 8),(39195,.late 3 9)],0x1000000240b7d8c8100000021b102ed610000001faa1ccb810000001c255435810000001ada6ff501000000171e815441000000171e815441000000127399554100000008f9e25ca10000000ac58dd68100000003973080010000000f942a75810000000c58efd4410000000c58efd4410000000979a0154100000003971e308100000003972cd681000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,23],⟨[0,1,2],[3,5]⟩⟩,[(19662,.vote 6 7),(18427,.vote 7 8),(10035,.nested 6 7),(18775,.nested 7 8),(891,.late 3 7),(32210,.late 3 9)],0x10000002088b77d410000001e8be91d610000001cd5b0864100000018df8488a10000001a2f3da9c100000015f5eca58100000014e9588b010000001204624381000000090232f6810000000781dfd1210000000300c1c2010000000e2c36a1c10000000b73467e8100000009021cfd810000000300af72810000000300be1881000000000000000,0x8,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,31],⟨[0,1,2],[3,5]⟩⟩,[(20616,.vote 6 7),(20210,.vote 7 8),(10115,.nested 6 7),(18207,.nested 7 8),(30852,.late 3 9)],0x10000001e4c136b810000001c71d6fe010000001ad9649f810000001751017da100000017921e7f4100000014a1a9b681000000139d35b00100000010f51a0581000000087a962a810000000710cad7a100000002d38d7e010000000abd3a7d81000000087a718b8100000002d37b2e8100000002d37b2e81000000000000000,0x40,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,0,1,7,7,15,63,63,47],⟨[0,1,2],[3,5]⟩⟩,[(19873,.vote 6 7),(19634,.vote 7 8),(8304,.gap 4 5),(8921,.nested 6 7),(16058,.nested 7 8),(27210,.late 3 9)],0x100000019f3ced1c100000018518de00100000016e952d3c100000014905e3901000000118e33bf410000000f714c1141000000140d5378410000000ef4a29d81000000077a56cd01000000063b40b461000000027e1f60010000000b53e5a841000000077a447d81000000027e180d01000000027e146381000000000000000,0x800,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,63],⟨[0,1,2],[3,5]⟩⟩,[(28160,.vote 6 7),(42915,.vote 7 8),(2411,.nested 6 7),(4339,.nested 7 8),(22175,.late 3 9)],0x100000017b46e1101000000165f9224610000001539ff840100000012bf90f70100000012bf90f7010000001045226a010000001045226a010000000dfafb7b8100000008a58f248100000005557afd0100000003fc95880100000002053ae38100000000ac64148100000000ac72ba81000000000000000,0x8000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,3],⟨[0,1,2],[5]⟩⟩,[(1937,.vote 7 9),(8158,.wait 7 8 7),(44699,.nested 8 9),(45205,.late 5 10)],0x10000002bc8afc4e10000002c001f7741000000283282788100000021e578d94100000021e578d9410000001b986f3a010000001b986f3a0100000015614a3f010000000efe5bfb810000001047dc0bc10000000ae439668100000002387f7481000000001cf41c010000002b29712ae100000027a1bdec8100000021632e5b4100000021632e5b410000001b249eca010000001b249eca0100000014fbf3dd010000000ea77fa7810000000fff79c5c10000000aaa512e8100000001fe973c81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,5],⟨[0,1,2],[3]⟩⟩,[(8617,.wait 7 8 7),(44967,.nested 8 9),(46416,.late 3 10)],0x10000002d87586bc10000002d4120d04100000029990085010000002327668bc10000002327668bc10000001cb5cc92810000001cb5cc9281000000165b5294210000000fd298a00100000010c41d20c10000000b490bf28100000002c124b7c10000000052e996010000002b791c174100000027fa70970100000021b24b68c100000021b24b68c10000001b6a263a810000001b6a263a8100000015392107210000000ed9dbde010000000ff4d529c10000000aa338c681000000021b518bc1000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [0,0,1,7,7,15,15,63,1,0,0,0,0] [0,0,1,7,7,15,63,63,127,5,0,0,0] 10 .one := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated8) (Vetted.join (Vetted.all validated9) (Vetted.all validated10))) (Vetted.join (Vetted.join (Vetted.all validated11) (Vetted.all validated12)) (Vetted.join (Vetted.all validated13) (Vetted.all validated14)))) (Vetted.join (Vetted.join (Vetted.all validated15) (Vetted.join (Vetted.all validated16) (Vetted.all validated17))) (Vetted.join (Vetted.join (Vetted.all validated18) (Vetted.all validated19)) (Vetted.join (Vetted.all validated20) (Vetted.all validated21))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated22) (Vetted.join (Vetted.all validated23) (Vetted.all validated24))) (Vetted.join (Vetted.join (Vetted.all validated25) (Vetted.all validated26)) (Vetted.join (Vetted.all validated27) (Vetted.all validated28)))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated29) (Vetted.all validated30)) (Vetted.join (Vetted.all validated31) (Vetted.all validated32))) (Vetted.join (Vetted.join (Vetted.all validated33) (Vetted.all validated34)) (Vetted.join (Vetted.all validated35) (Vetted.all validated36))))))
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .split [.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.leaf ⟨[0,0,1,7,7,15,15,63,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,47],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,7,15,15,63,63,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,79],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,111],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,127],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,191],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,255],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,319],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,383],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,447],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,63,511],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,7,7,15,15,63,79],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,111],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,127],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,191],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,63,255],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,7,7,15,15,79],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,111],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,15,127],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,23,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,23,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,23,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,23,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,23,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,23,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,23,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,23,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,23,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,23,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,23,87],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,23,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,23,127],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,31,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,31,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,31],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,7,15,31,47,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,95],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,7,15,31,47,127,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,127],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,175],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,191],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,255],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,383],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,127,511],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,7,7,15,31,47,175],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,191],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,47,255],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,31,63,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,31,63,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,63,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,63,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,63,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,63,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,63,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,63,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,63,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,63,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,63,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,63,127],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,63,191],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,63,255],false⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,7,7,15,31,95],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,31,127],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,47,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,47,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,47,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,47,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,47,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,47,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,47,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,47,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,47,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,47,63],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,47,111],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,47,127],false⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,7,7,15,63,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,63,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,47],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,7,15,63,63,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,5],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,7],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,15],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,23],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,31],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,47],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,63],false⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,7,7,15,63,63,127,1],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,2],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,3],false⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,7,7,15,63,63,127,5],false⟩ [⟨[0],[1]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.reserve]],.reserve,.reserve],.reserve]]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [0,0,1,7,7,15,15,63,1,0,0,0,0] [0,0,1,7,7,15,63,63,127,5,0,0,0] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,63,1],⟨[0],[]⟩⟩,[(47807,.height 8),(6344,.wait 6 7 6),(45849,.nested 7 8)],0x100000030f87ad8410000002e689acac10000002a58c5e4810000002a58c5e48100000023b910f0c10000001d300f31010000001d0e026301000000167f53d641000000167f53d6410000000fce987b810000001818da1301000000122ea5f741000000122ea5f7410000000c4471db81000000026d21c601000000007009a4010000002e9045d241000000282895b081000000282895b08100000021c0e58ec10000001b6fe8a1010000001b4ddbd30100000014f732184100000014f73218410000000e7e7b8f8100000016c8bd270100000011168ddd4100000011168ddd410000000b645e9381000000018d0e7e01000000000000000,0x2,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,2],⟨[0],[1]⟩⟩,[(6586,.wait 6 7 6),(46475,.nested 7 8),(46939,.late 1 9)],0x10000002c90da29a10000002cfe601d2100000029448a0f0100000026abb5868100000022b93049c10000001c456765810000001c220e140100000015a860f78100000015a860f7810000000f0b5a898100000017563ebd0100000011875245c100000011875245c10000000bb865ce8100000001d14dad81000000001a8ce0010000002c6c594d2100000028bfc9af010000002241b659c10000001bdb33e5810000001bb7da9401000000154b73e781000000154b73e7810000000ebbb3e9810000001706981d010000001144f215c10000001144f215c10000000b834c0e81000000019c33ed81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,3],⟨[0],[1]⟩⟩,[(7672,.wait 6 7 6),(44908,.nested 7 8),(47420,.late 1 9)],0x10000002df4dd1a810000002bbc8f20810000002a89fa2801000000280790260100000023fc12b3010000001d899eea010000001d6071680100000016e720b40100000016e720b4010000001044a27e0100000017595d140100000011a6f5070100000011a6f507010000000bf48cfa0100000002ffa61201000000008fbce00100000027bb49c801000000217540c3010000001b4aab6a010000001b217de80100000014f00ba40100000014f00ba4010000000e956bde0100000015aa267401000000103f9cd701000000103f9cd7010000000ad5133a0100000001e02c5201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,5],⟨[0],[1]⟩⟩,[(7641,.wait 6 7 6),(44935,.nested 7 8),(47423,.late 1 9)],0x10000002df16cc5610000002a77c544210000002803f11fc10000002a86be024100000023f88f24010000001d85b78c410000001d5cb4a28100000016e307392100000016e3073921000000104056e601000000175ca75d0100000011a914d9c100000011a914d9c10000000bf582568100000002faf63fc1000000008e5d500100000027beeb72410000002177eb3c010000001b4c424c410000001b233f628100000014f0c0a12100000014f0c0a1210000000e953ef60100000015b18f6d0100000010452b91c100000010452b91c10000000ad8c7b68100000001de3b9fc1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,7],⟨[0],[1]⟩⟩,[(7655,.wait 6 7 6),(44973,.nested 7 8),(47372,.late 1 9)],0x10000002d3e63aa410000002a663811c100000027f310c64100000027f310c64100000023e969e8010000001d77cf17c10000001d4eb8f18100000016d6451ae100000016d6451ae10000001034bb1e01000000175135ad01000000119f39a841000000119f39a8410000000bed3da38100000002f1a724410000000089459a01000000217fb0b3010000001b52b8afc10000001b29a2898100000014f5d17fe100000014f5d17fe10000000e98ea500100000015b564df0100000010480ba74100000010480ba7410000000adab26f8100000001df1bf041000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,15],⟨[0],[1]⟩⟩,[(9082,.wait 6 7 6),(43280,.nested 7 8),(47638,.late 1 9)],0x10000002cbd44e9e100000029e10297a1000000276a55c7e1000000276a55c7e1000000221766a5e10000001e81b6d4e10000001be5d7db6100000017e0d8362100000017e0d83621000000113ff99761000000170c006401000000118757c401000000118757c4010000000c02af240100000003fe3c59e100000000f95de4010000001ac92ab08100000014a4fb03c100000014a4fb03c10000000e80cb5701000000141fe6b8010000000f17ed0a010000000f17ed0a010000000a0ff35c0100000002386bfd81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,23],⟨[0],[1]⟩⟩,[(2672,.vote 6 7),(60287,.vote 7 8),(4506,.wait 6 7 6),(7547,.nested 7 8),(24988,.late 1 9)],0x10000001a5079bb0100000018d0607c810000001785902701000000178590270100000014baa6930100000011ce49d251000000129f2a3b010000000faa5d5b810000000f2c6918410000000cf29c46010000000d5eee72610000000b65e840c10000000af9f2504100000008e5eea281000000061a05d10100000003e5fb660100000004dcbffa4100000003daf0cdc10000000333a7c70100000001a6f3c1c10000000119f7d681000000011a053581000000000000000,0x30000000000008000000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,31],⟨[0],[1]⟩⟩,[(9991,.vote 6 7),(65783,.vote 7 8),(82,.wait 6 7 6),(138,.nested 7 8),(24006,.late 1 9)],0x10000001b837d22810000001a127c1e4100000018d4abf08100000018d4abf0810000001625dabe8100000013772a8c41000000137738388100000010c99c0bc100000010c7a2acc10000000e1995d48100000010091a5f410000000d5e1cca810000000d5c236b810000000ab0a77f0100000005600097010000000555bce8010000000012140d01000000000f7d35810000000007c4868100000000052daf01000000000521d781000000000000000,0x302aa0080200c00a00400,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,47],⟨[0],[1]⟩⟩,[(49789,.vote 4 5),(6580,.vote 7 8),(3246,.both 4 5),(8975,.nested 7 8),(11218,.late 1 7),(20193,.late 1 9)],0x10000001d15dcc0810000001b3308a06100000019932fb78100000019932fb78100000016175619e100000012934a9bb100000011a1de1b810000000e82e2e7e100000010b7e262c10000000c62fe4ac10000000d536305a100000008b4a172210000000abcdfb621000000075f2f33a10000000644bf6e010000000281e62c0100000009445cfe210000000644cd29a1000000048a4d67810000000281f128810000000281e62c01000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,63,63,1],⟨[0],[]⟩⟩,[(19619,.height 9),(47304,.vote 7 8),(9776,.vote 8 9),(3582,.gap 6 8),(1513,.nested 7 8),(18206,.nested 8 9)],0x100000019693abec10000001864ca61c100000016b5b4b74100000016b5b4b74100000014022eafc1000000114ea8a841000000114ea8a8410000000e9b22a0c10000000e9b22a0c10000000bf26efc010000000dd3599bc10000000b864eee410000000b864eee41000000094416a3810000000675be278100000004945c8301000000024f0d344100000000ec569fe10000000165452e810000000050da3e010000001765162d4100000014d9fd44c100000014d9fd44c1000000124ee45c410000000fc3cb73c10000000fc3cb73c10000000d38b28b410000000d38b28b410000000ab86c05810000000c8ff0a3c10000000a6b5315410000000a6b531541000000085187e981000000058c956f0100000003f2a8070100000001877a3361000000006c37db8100000000ccf6b401000000000000000,0x880000000,8⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,2],⟨[0],[1]⟩⟩,[(4978,.gap 6 8),(28806,.nested 7 8),(32789,.nested 8 9),(33427,.late 1 10)],0x100000022d6585041000000231ed73d810000002079c754e10000001ea4ba6d610000001bd2e63821000000172c051b61000000172c051b61000000128523fea1000000128523fea10000000eac4c3e610000001314ff15010000000efc89ee410000000efc89ee410000000bb21e240100000003c2774be100000001e5211d810000000ab392910100000008556105010000000165db5401000000002481b4010000002243cd05810000001fb0fdf6e10000001b1c5db4210000001687bd71610000001687bd716100000011f31d2ea100000011f31d2ea10000000e2c8648610000001282f845010000000e7cc3f8410000000e7cc3f8410000000b4499080100000003673309e1000000019c1db5810000000a460d7501000000080c5d9d01000000011cd7ec01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,3],⟨[0],[1]⟩⟩,[(5366,.gap 6 8),(28077,.nested 7 8),(32370,.nested 8 9),(34188,.late 1 10)],0x100000024138843c10000002279c81a01000000219cb2bc010000001fcda441010000001ce30b1a8100000018296379010000001829637901000000136fbbd781000000136fbbd7810000000f7ee6bbc100000013ab1070c10000000f8aee91410000000f8aee91410000000c339f37810000000479f26d410000000261b66d010000000b7522918100000008a846f1810000000201d6f801000000006806dc010000001f608d02010000001adae8ce810000001655449b010000001655449b0100000011cfa0678100000011cfa067810000000e12ceb9c1000000120af500c10000000e1ed68f410000000e1ed68f410000000afb8aa3810000000375e147410000000191a8b5010000000a3e50418100000007d839398100000001330b8401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,5],⟨[0],[1]⟩⟩,[(5339,.gap 6 8),(28104,.nested 7 8),(32375,.nested 8 9),(34182,.late 1 10)],0x1000000240fa08241000000218e6c23610000001fc9e3dda1000000219904a8210000001cdf7fd0e10000001825faf9a10000001825faf9a1000000136c762261000000136c7622610000000f7bf5412100000013ace705810000000f8c222f410000000f8c222f410000000c34614f010000000476e3a6a10000000260cfb6810000000b722c830100000008a8f3100100000001ff1f2b01000000006765ba010000001f605529210000001ada832ee10000001654b134a10000001654b134a100000011cedf3a6100000011cedf3a610000000e12113621000000120f501d810000000e223e24410000000e223e24410000000afe30210100000003746555a100000001920442810000000a3d27a00100000007da279c010000000131800201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,7],⟨[0],[1]⟩⟩,[(5341,.gap 6 8),(28119,.nested 7 8),(32392,.nested 8 9),(34148,.late 1 10)],0x1000000238ec7e3c10000002181e182410000001fbdcc77c10000001fbdcc77c10000001cd48091c1000000181bd59fc1000000181bd59fc100000013632aadc100000013632aadc10000000f739f290100000013a3c86d410000000f83ec22410000000f83ec22410000000c2d2f448100000004700a6a81000000025b37d4010000000b6be4d88100000008a42f948100000001fa929e0100000000647aa8010000001ade1b49c10000001657adabc10000001657adabc100000011d1400dc100000011d1400dc10000000e13f1dd010000001211ddcd410000000e243ed6410000000e243ed6410000000affbf4c810000000374d7c68100000001924284010000000a3e74e08100000007db3a448100000001319d4e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,15],⟨[0],[1]⟩⟩,[(5391,.gap 6 8),(28126,.nested 7 8),(32439,.nested 8 9),(34043,.late 1 10)],0x10000002233be0821000000202874d5010000001e65c3a7210000001e65c3a7210000001a97c9462100000017ff2bac21000000162f2081a100000013492bb5e100000013492bb5e10000000f5c57fe21000000138224fa010000000f6661e0c10000000f6661e0c10000000c13cb0601000000045dff94a10000000249ec56810000000b58062d0100000008934aa10100000001ec09ea01000000005bc81801000000166227402100000011da0b55e100000011da0b55e10000000e1b1baa210000001213049a010000000e25258cc10000000e25258cc10000000b0072be0100000003788b58a100000001925c26810000000a44ade50100000007dbba7101000000013479ba01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,23],⟨[0],[1]⟩⟩,[(16913,.vote 7 8),(18224,.vote 8 9),(11280,.nested 8 9),(14101,.late 1 7),(14101,.late 1 8),(25381,.late 1 10)],0x10000003789920ce10000003451edce41000000318c8c6fe1000000318c8c6fe10000002b8f86d2e10000002540aaf68100000026afc7206100000020621337610000001fac8b0c610000001a793bec810000001b42ec010100000017525aa50100000016b0fe0d010000001298158b010000000fc241c68100000009748a34010000000e2ee5470100000007e12a0b0100000007e12a0b010000000326dd9e0100000018b03f660100000013f5fa4c010000000fc22f77010000000c9b51d90100000009747b8e0100000007e117bb810000000326cef80100000007e12a0b010000000326dd9e010000000326dd9e01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,63,63,31],⟨[0],[1]⟩⟩,[(20351,.vote 7 8),(16150,.vote 8 9),(11043,.nested 8 9),(13804,.late 1 7),(13804,.late 1 8),(24848,.late 1 10)],0x1000000365c5fe2b100000033360e73b1000000307f98aab1000000307f98aab10000002aa2d172b100000024864fe2c1000000256ffb25410000001fe23043810000001f29e37a410000001a3a11e1410000001aff900be1000000172432d94100000016863a2cc100000012835ecf010000000f6d7b33210000000941b6ba810000000de2819d0100000007b6bfe38100000007b6bfe3810000000315edae01000000138a798b810000000f6d5200410000000c5772f841000000094195c50100000007b6a900210000000315db5e8100000007b6ad94010000000315df08010000000315df0801000000000000000,0x20,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,47],⟨[0],[1]⟩⟩,[(19700,.vote 7 8),(19956,.vote 8 9),(10495,.nested 8 9),(13118,.late 1 7),(13118,.late 1 8),(23613,.late 1 10)],0x1000000338d6aede1000000308f2c31810000002dfb39f2e10000002dfb39f2e1000000286908f7e100000022b59405e1000000232f8d3a410000001d9d5c3f410000001e4c83b98100000018ec5c314100000019a8067d6100000015679c26c100000015fdbdfd410000001197cb31010000000ea924bfa100000008cbe598810000000d31c7ea0100000007548b820100000007548b820100000002ee9e340100000012920ae9810000000ea9327b410000000bba94474100000008cbf095010000000754993da100000002eea9308100000007548b820100000002ee9e340100000002ee9e3401000000000000000,0x40,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,63],⟨[0],[1]⟩⟩,[(18847,.vote 7 8),(13245,.vote 8 9),(8480,.nested 7 8),(16603,.nested 8 9),(12274,.late 1 7),(1674,.late 1 8),(28877,.late 1 10)],0x10000002d5b75ae210000002ac92ecbc100000028923a032100000028923a032100000023c8fe58210000001ecfb367610000001f7feb67410000001ab6afbc410000001ab6afbc410000001751b7ae410000001696a646c1000000132c9411c1000000132c9411c10000001075ea35010000000db79a0821000000083af51a810000000c5875260100000006dbcf4e0100000006dbcf4e0100000002be52ec010000000db7957441000000083af1710100000006dbcaba2100000002be4f428100000006dbcf4e0100000002be52ec0100000002be52ec01000000000000000,0x40,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,79],⟨[0],[1]⟩⟩,[(2023,.vote 4 5),(24694,.vote 7 8),(14655,.vote 8 9),(13028,.nested 7 8),(29314,.late 1 9),(16285,.late 1 10)],0x10000003100ba32010000002e43cf75610000002be82125010000002be821250100000026cf88180100000021d3df7d81000000217d0e26010000001c647519010000001c6475190100000017a90b07010000001fbbf7b7c10000001a928a32010000001a928a320100000015d72020010000000cbd7af7010000000aeb9010010000000c221e040100000009199683010000000575c0b50100000003a3d5ce0100000011729d5e810000000dd51de1010000000dd51de1010000000aeb9eb60100000003a3e4740100000003a3d5ce01000000000000000,0x480,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,95],⟨[0],[1]⟩⟩,[(26024,.vote 7 8),(14979,.vote 8 9),(13070,.nested 7 8),(29408,.late 1 9),(16518,.late 1 10)],0x1000000312cf1c6810000002e6b0046410000002c0afdb4810000002c0afdb48100000026e909a28100000021c715908100000021c71590810000001ca5217e810000001ca5217e8100000017e0a94f010000001fee801e810000001acc8c0c810000001acc8c0c81000000160813dd010000000ce1c966010000000b0933f4010000000c3f10e781000000092e022c410000000589c0560100000003b12ae4010000000de075ee810000000af493310100000003a6de2c0100000003a6d6d901000000000000000,0x480,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,111],⟨[0],[1]⟩⟩,[(16881,.vote 7 8),(1578,.vote 8 9),(30526,.both 4 5),(17005,.late 1 8),(17005,.late 1 9),(17005,.late 1 10)],0x10000003010d020810000002d00a51ce10000002a5d431b810000002a5d431b8100000024e9e726e10000002360486d0100000019026afc2100000016f86a218100000024c2c94b4100000017bc23f1810000001f51b37d4100000012e9d531c10000002125998ae100000013889c40010000000cd897e20100000009c44e20010000000cab724401000000098095b30100000005b38d050100000003cd08ae0100000016873b0cc10000000b671a0a0100000003cd08ae0100000003cd08ae01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,127],⟨[0],[1]⟩⟩,[(27208,.vote 7 8),(16008,.vote 8 9),(12619,.nested 7 8),(28392,.late 1 9),(15773,.late 1 10)],0x10000002f3e233e410000002c974361610000002a4e911f410000002a4e911f41000000255eff0041000000206f6ce141000000206f6ce1410000001b7fdac2410000001b7fdac24100000016ea8ab7810000001eac27fa4100000019bc95db4100000019bc95db41000000152745d0810000000c56e251010000000a939d6a010000000bc0867ec100000008d0663ea10000000549ceb501000000038689ce010000000a93a86681000000038689ce01000000038694ca81000000000000000,0x1280,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,191],⟨[0],[1]⟩⟩,[(69029,.vote 4 5),(5735,.vote 6 7),(5974,.wait 6 7 6),(6534,.late 1 9),(12728,.late 1 10)],0x1000000141c59290100000012f4440fc100000011f5420f0100000011f5420f010000000fce2af5010000000d9d4b9e210000000ce8e718810000000ad1d833c10000000ad1d833c100000008d90a5d210000000a4dbfac010000000755673c010000000755673c0100000005d93b040100000008a61e93c10000000561b9c10100000005e6fbee8100000002ee9e34010000000561c05e2100000002d84d500100000003a6b8d7210000000175e0e4010000000175e62e81000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,255],⟨[0],[1]⟩⟩,[(76966,.vote 4 5),(251,.vote 7 8),(5140,.late 1 9),(17643,.late 1 10)],0x10000001a9c61ba01000000193e2d496100000018108e0d0100000018108e0d010000001584ba600100000012f8e6b301000000106d1306010000000de13f59010000000de13f59010000000b556bac01000000106d1306010000000b556bac010000000b556bac0100000008c997ff0100000008c997ff01000000063dc4520100000007e314c40100000005ea4f930100000005ea4f930100000003f18a620100000001261cf801000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,319],⟨[0],[1]⟩⟩,[(9482,.nested 7 8),(4741,.successor 8),(30963,.late 1 7),(19111,.late 1 8),(35704,.late 1 10)],0x100000052757c52010000004d4ef6dd4100000048df5b7c0100000048df5b7c010000003f493aa60100000035732744a100000037062b92010000002d700abc010000002d700abc0100000026107acac10000002286d824010000001c669317010000001c669317010000001711c438810000001711b93c010000000a61935b010000001f24c50d81000000114d5414c1000000114d4aed0100000006ebb79201000000114d5414c100000006ebbee50100000006ebb79201000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,0,1,7,7,15,15,63,63,383],⟨[0],[1]⟩⟩,[(589,.height 9),(50000,.late 1 8),(49411,.late 1 10)],0x1000000649534e0010000005e9d20c3e100000059682f000100000059682f00010000004e3b292001000000430e234001000000430e23400100000037e11d600100000037e11d60010000002cb41780010000003b9aca0001000000306dc42001000000306dc420010000002540be4001000000165a0bc00100000010c388d0010000002540be40010000001bf08eb00100000010c388d0010000000b2d05e0010000000b2d05e001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,447],⟨[0],[1]⟩⟩,[(9386,.gap 6 8),(35922,.late 1 7),(54693,.late 1 10)],0x10000005296d85c010000004d25f90661000000487654470100000048765447010000003e55d0320100000034354c1d01000000394591d1010000002f250dbc010000002f250dbc010000002a14cf5b010000001ff443f3010000001ae40592010000001ae405920100000015d3c731010000002327c1fd01000000103d444101000000259a5743010000001256567d010000001bf0a0ff810000000c398efe010000000a208b6801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,63,511],⟨[0],[1]⟩⟩,[(3270,.height 3),(10317,.nested 0 1),(86413,.late 1 10)],0x10000005f41faee310000005fd58e8951000000581e0eeeb100000055cfb700b10000004e183505b1000000439a12010100000044552e650100000039f1c64a0100000039f1c64a0100000030497a930100000039f1c64a0100000030497a930100000030497a930100000026a12edc0100000026a12edc010000001cf8e3250100000026a12edc010000001cf8e325010000001cf8e325010000001350976e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,79],⟨[0],[1]⟩⟩,[(51983,.vote 5 6),(24008,.late 1 8),(24008,.late 1 9)],0x10000002d9cdd58010000002abacb9201000000283f1da801000000283f1da80100000022e15df8010000001d839e48010000001d839e48010000001825de98010000001740e9500100000011e329a0010000001576fec00100000011e329a00100000011e329a0010000000d6a5f3801000000080c9f8801000000055dbfb0010000000abb7f6001000000080c9f8801000000080c9f8801000000055dbfb001000000000000000,0x80000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,95],⟨[0],[1]⟩⟩,[(54639,.vote 5 6),(22681,.late 1 8),(22681,.late 1 9)],0x10000002b17724b01000000285e2c2a410000002605a115010000002605a1150100000020f3cfdf010000001be1fea9010000001be1fea90100000016d02d7301000000164e65540100000010e60eb401000000164e65540100000010e60eb40100000011be5c3d010000000cac8b0701000000079ab9d1010000000511d13601000000079ab9d1010000000511d13601000000000000000,0x200000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,111],⟨[0],[1]⟩⟩,[(32101,.vote 4 5),(4881,.vote 5 6),(480,.vote 7 8),(20846,.both 4 5),(20846,.late 1 8),(20846,.late 1 9)],0x10000002501f54281000000228118cc01000000205923ee81000000205923ee810000001bdc28a1e10000001a0b420e010000001232d9eb21000000100a47488100000019f82b5cc10000000f95cab80100000016134b96410000000c1250d0c100000015796df5e10000000bbaa4c20100000006fd39fe0100000004a8d154010000000bfdb760c100000004a8d15401000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,127],⟨[0],[1]⟩⟩,[(61687,.vote 5 6),(9612,.late 1 8),(22338,.late 1 9),(6363,.slope 7 8)],0x10000001e59d2b5010000001c6eb595c10000001ac7b9eb010000001ac7b9eb010000001735a1210100000013a388570100000013a388570100000010116f8d010000000e49eeaa010000000ab793f5010000000e4a518a810000000ab838c0810000000ab838c08100000007261ff681000000055b252f01000000039218ca01000000039218ca01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,191],⟨[0],[1]⟩⟩,[(58012,.vote 4 5),(8449,.vote 5 6),(6827,.vote 6 7),(8634,.wait 6 7 6),(18078,.late 1 9)],0x100000013f0d51a0100000012daf31cc100000011eb9de00100000011eb9de0010000000fe666a6010000000dd30c23e10000000d484e4ca10000000b5a42bb61000000096892c381000000085a60d781000000074c30d601000000052fccfe01000000052fccfe0100000004219b120100000007b08479e1000000040a6e7401000000021c61ed81000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,15,63,255],⟨[0],[1]⟩⟩,[(63775,.vote 4 5),(3491,.nested 0 1),(3491,.nested 5 6),(29242,.late 1 9)],0x10000001f9336fa810000001fc51e3bc10000001d484a4b010000001c808899010000001a03ab7d010000001709f551c1000000137a6de101000000104ec749410000000f2b777b010000000c18c91981000000158f1d11010000000e0c2d56810000000d127b380100000009cddc6a0100000009061ab80100000006893d9c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,79],⟨[0],[1]⟩⟩,[(7378,.gap 4 6),(20583,.nested 5 6),(13980,.successor 6),(18350,.late 1 5),(39709,.late 1 8)],0x10000002e9975a6810000002b1d041561000000281c60d581000000281c60d581000000219f4c04810000001fa1018ea100000014a5226281000000132b543ec1000000132b43c40100000008a047d30100000019e0e7f3c10000000e608b8b210000000e607dcf8100000005c039a6010000000e60793ba100000005c035fc8100000005c02b0001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,95],⟨[0],[1]⟩⟩,[(26941,.nested 5 6),(13471,.successor 6),(6220,.late 1 6),(53368,.late 1 8)],0x1000000356428764100000031d03630c10000002ebb54ea410000002ebb54ea410000002812815e4100000023abc8d101000000222078dd810000001db9c0504100000011d5ebbb810000000d6071b7010000001db9af3941000000164b420b610000000d6063110100000008eaecb60100000008eae1b981000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,111],⟨[0],[1]⟩⟩,[(33169,.gap 4 6),(246,.late 1 5),(66585,.late 1 8)],0x1000000361bdb708100000032189389e10000002ea3ce93810000002ea3ce9381000000272bc1b681000000236fb79e81000000183ba7fc81000000147f9de4810000001dd6ceab010000000ee9174b01000000267d13b20100000016530951010000001bf08eb0010000000ee20636010000000778058a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,15,127],⟨[0],[1]⟩⟩,[(38422,.vote 5 6),(5935,.nested 0 1),(5935,.nested 5 6),(49708,.late 1 8)],0x10000002ed8db82410000002f2dc9cec10000002af33456c1000000299f99dcc100000025650c12c10000002001571e01000000202bca6d410000001ac815788100000014901ff7810000000f56de5201000000184b426ea10000001252f9e48100000010aa78cc010000000b1c508801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,23,1],⟨[0],[]⟩⟩,[(21676,.height 7),(27196,.vote 3 4),(29044,.vote 6 7),(467,.nested 3 4),(526,.successor 4),(7950,.both 5 6),(13141,.nested 6 7)],0x100000015b909fa0100000014fd0e328100000012eee4524100000012eee452410000001037224ec10000000c14fe94610000000c14d8cc810000000989cdedc100000007a18234a100000005b91b0441000000065bd017c100000004c4e4acf100000001e8606a010000000c2f27e8010000000a593275410000000a593275410000000895a0a6c1000000065bdd5661000000065bc6c12100000004c4dce4c100000002dc912ba100000001e85a304100000002dc795de100000001e85686c1000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,0,1,7,7,15,23,2],⟨[0],[1]⟩⟩,[(5443,.vote 3 4),(32553,.vote 6 7),(662,.nested 3 4),(745,.successor 4),(11265,.both 5 6),(18620,.nested 6 7),(30712,.late 1 8)],0x10000001c967880e10000001c0b56946100000019ef90746100000018e533fa610000001615c182e1000000111e488531000000111e3ff9b10000000d83b054110000000acfb96ed1000000081bc909a100000009026fc74100000006c1d82a0100000002b3e8e8010000000f6b7e81210000000ea9acd5210000000c29d257a100000009028dcd3100000009028541b100000006c1ea1011000000040df32ad100000002b3f739a1000000040debd7d100000002b3f739a1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,23,3],⟨[0],[1]⟩⟩,[(25098,.vote 6 7),(800,.nested 3 4),(900,.successor 4),(13608,.both 5 6),(22493,.nested 6 7),(37101,.late 1 8)],0x1000000216ec1b9e10000001f84e812e10000001e3a9cc1810000001cf8d8ee010000001993bba4c100000014adef0e4100000014adeaa08100000010536d56610000000d0f885ec100000009cba78a810000000ae24316010000000829b461410000000343e06001000000112b1f13010000000e262e26410000000ae24dee410000000ae24cb5c10000000829bc666100000004e5d76ec10000000343e6ca8100000004e5d1f0810000000343e32101000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,23,5],⟨[0],[1]⟩⟩,[(27099,.vote 6 7),(779,.nested 3 4),(876,.successor 4),(13244,.both 5 6),(21892,.nested 6 7),(36110,.late 1 8)],0x1000000208a25cb010000001e10cc1a410000001c32bd87810000001d6be86d8100000018e4d7d8c10000001420848941000000142085a1410000000fe3cb01410000000cb6411dc10000000988b4cf810000000a97d47b4100000007f1dc58e1000000032d8f7c0100000010b5b01c410000000dc56745810000000a97d615410000000a97de048100000007f1e44b4100000004c45a67c1000000032d95d78100000004c44f6b41000000032d873181000000000000000,0x200,5⟩,
  ⟨⟨[0,0,1,7,7,15,23,7],⟨[0],[1]⟩⟩,[(30687,.vote 3 4),(3919,.vote 5 7),(15819,.vote 6 7),(11017,.nested 6 7),(13771,.late 1 6),(24788,.late 1 8)],0x10000002279763cc10000002028c250210000001e2a47afc10000001e2a47afc10000001a29e5dd81000000137e95b8c1000000137e9480410000000f63eebde10000000c4ff40641000000093bf68f810000000b22db5601000000085a2480810000000313fba2010000000dd9f755810000000a42a2d2c10000000a42a19a4100000007b1f9a8e1000000049dfef1410000000313ff4b81000000049df973010000000313fba201000000000000000,0x1000,5⟩,
  ⟨⟨[0,0,1,7,7,15,23,15],⟨[0],[1]⟩⟩,[(45015,.vote 3 4),(23045,.vote 6 7),(338,.successor 4),(9203,.both 6 7),(4330,.late 1 6),(15463,.late 1 8),(2605,.slope 5 6)],0x10000001169b37611000000103974d8b10000000f336b33110000000f336b33110000000d06ce861100000009555ddbe100000008519a0401000000070619a041000000063398baa100000004a6b72aa10000000546521c2100000003e0294b91000000018ce7b8e100000004aea6b1410000000325d652110000000253556c71000000018ce7b8e1000000018cd2ea01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,23,23],⟨[0],[1]⟩⟩,[(36500,.vote 3 4),(15875,.nested 3 4),(15875,.late 1 6),(15875,.late 1 7),(15875,.late 1 8)],0x100000022271b79410000001f4b0c4ee10000001cd48b8e410000001cd48b8e4100000017f387a1810000000ff7afc1010000001a056a44010000000ff7afc10100000008deefdd0100000008deefdd010000001100a1124100000008deefdd01000000038c5ff2010000001100a1124100000008deefdd01000000038c5ff20100000009c207d981000000038c5ff201000000000000000,0x800000,6⟩,
  ⟨⟨[0,0,1,7,7,15,23,31],⟨[0],[1]⟩⟩,[(43614,.vote 3 4),(9170,.vote 6 7),(11804,.nested 3 4),(11804,.late 1 6),(11804,.late 1 7),(11804,.late 1 8)],0x10000001ab6bb5501000000189667098100000016c196190100000016c19619010000001320dea2010000000d3126c801000000145d208c010000000d3126c80100000007ea4a780100000007ea4a78010000000c884b3e01000000069893640100000002a36e2801000000069893640100000002a36e280100000002a36e2801000000000000000,0x4000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,23,47],⟨[0],[1]⟩⟩,[(65056,.vote 3 4),(15851,.vote 6 7),(9546,.late 1 7),(9546,.late 1 8)],0x10000001222ecde0100000010fd74ba810000001000b2e2010000001000b2e2010000000dde78e601000000099a04ee010000000888e7f0010000000777caf2010000000888e7f0010000000666adf401000000044473f801000000033356fa01000000022239fc01000000033356fa01000000022239fc01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,23,63],⟨[0],[1]⟩⟩,[(52462,.vote 3 4),(1497,.vote 6 7),(15347,.nested 3 4),(15347,.late 1 7),(15347,.late 1 8)],0x100000018b126b8c100000016d95808810000001542fd26c10000001542fd26c1000000124298c7010000000b2d83da0100000013197533d10000000b9a09970100000008d3a6758100000008d3a675810000000b26071a8100000005253e5b01000000036e299201000000036e299201000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,23,87],⟨[0],[1]⟩⟩,[(19467,.vote 5 6),(806,.nested 3 4),(907,.successor 4),(13713,.both 5 6),(18386,.late 1 6),(46720,.late 1 8)],0x100000034f3473421000000310a8347610000002dac949e210000002dac949e21000000268598eda10000001f1f326a7100000022d25bece10000001b6bf61ae100000010525982d10000000c9f1e95a10000001cf14635d1000000164daa4b810000000a715700010000000b1990b6d10000000766646fa1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,23,95],⟨[0],[1]⟩⟩,[(19421,.vote 5 6),(524,.successor 4),(14248,.both 5 6),(18393,.late 1 6),(47413,.late 1 8)],0x1000000359997f30100000031a6117bc10000002e3ede69010000002e3ede690100000026f322c3010000001fa7617581000000232f328a010000001be376e40100000010980658810000000cd42716010000001f7d36b7c100000016a8cfd6410000000a98fe5e010000000787a7e701000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,23,127],⟨[0],[1]⟩⟩,[(38801,.vote 3 4),(5898,.nested 0 1),(5898,.nested 3 4),(49403,.late 1 8)],0x10000002e3afaa3810000002e8f4e26610000002a5b67dd810000002909eb61810000002500290c010000001a116bff010000001d8752c4810000001615b9840100000014c43d080100000010904b230100000017bb951f0100000010904b23010000000b0adcc201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,1],⟨[0],[]⟩⟩,[(20945,.height 7),(17988,.vote 3 4),(40406,.vote 6 7),(285,.successor 4),(7749,.both 5 6),(12627,.nested 6 7)],0x100000015085cc0210000001453bb4ba10000001256ce42e10000001256ce42e10000000fad672ca10000000bc6a030310000000bd4be7e11000000094bee71f1000000076ff9fad10000000593f42ca100000004a5f05b2100000001dbf5b4010000000bbc903c2100000009f8fc98e100000009f8fc98e1000000083d905ca10000000632bf14310000000640dd621100000004a6082ff100000002ca13b8d100000001dc08c4a100000001dbfdc821000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,2],⟨[0],[1]⟩⟩,[(28443,.vote 6 7),(13144,.wait 5 6 5),(22018,.nested 6 7),(36395,.late 1 8)],0x100000020e253ea81000000203c99dd210000001dbd4937c10000001c8250e4c1000000190e881d41000000145a51f481000000149cdfb7c1000000101164b2410000000cdac34d8100000009a40fbb010000000808a3c4010000000336a8960100000011c6a33a2100000010e2a6dfc10000000dcf3a10410000000ab65832810000000af8e5f5c10000000808bf3b4100000004d21dd6810000000336be8f010000000336a73a01000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,0,1,7,7,15,31,3],⟨[0],[1]⟩⟩,[(23867,.vote 6 7),(9169,.wait 5 6 5),(21184,.nested 6 7),(7283,.late 1 6),(38496,.late 1 8)],0x100000028464cb92100000025d2603501000000240bd4e82100000022dccac8210000001e56906f210000001881b40aa100000018f598a8510000001358ef65310000000f7a5107010000000b9bbe9a0100000009ac8154b100000003de99c00100000014916de82100000010cb764f210000000ce5e6caa10000000d59cb685100000009ac6f053100000005cdd0a70100000003de8b1a0100000003de9a83c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,5],⟨[0],[1]⟩⟩,[(22992,.vote 6 7),(10120,.wait 5 6 5),(21822,.nested 6 7),(6087,.late 1 6),(38978,.late 1 8)],0x100000027cedf5c4100000024cc1f4ea1000000227782ce0100000023afad5b010000001e0a462981000000184973008100000018b6bdc1c1000000132c7f1f410000000f56d355810000000b811bc1010000000996342c0100000003d5ac98010000001458fafb01000000109e6a15810000000cc86d38810000000d35b7f9c100000009964fa34100000005c0a3d98100000003d5c2910100000003d5b05801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,7],⟨[0],[1]⟩⟩,[(22246,.vote 6 7),(11435,.wait 5 6 5),(22599,.nested 6 7),(4307,.late 1 6),(39413,.late 1 8)],0x1000000268b0e33a100000023eb0570a100000021a8375ba100000021a8375ba10000001d670484e100000017cd5b1d21000000183057795100000012ca8c9ab10000000f0865d1c10000000b464cd28100000009654e1c9100000003c21ad401000000103fa69ee10000000c870aa1210000000cea06fd5100000009654988b100000005a322bfc100000003c2172a8100000003c223a941000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,15],⟨[0],[1]⟩⟩,[(55985,.vote 3 4),(23142,.vote 6 7),(5890,.nested 6 7),(11301,.late 1 8),(3681,.slope 5 6)],0x100000009d164f4810000000923aedba1000000088e11f581000000088e11f581000000074abef68100000004c418f881000000046fd725810000000356a510010000000442091281000000033de59d01000000028a4f7e0100000001359eb201000000013bfc5581000000006957c601000000013bfc558100000000d2a8390100000000d2a0e601000000000000000,0x206000000000000000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,31,23],⟨[0],[1]⟩⟩,[(35399,.vote 3 4),(8257,.vote 6 7),(9555,.nested 3 4),(11072,.nested 6 7),(10805,.late 1 6),(23395,.late 1 8),(1518,.slope 5 6)],0x10000001a929e56410000001884eb554100000016c0260e4100000016c0260e4100000013320580810000000dc57edb01000000142614c0010000000d58fdc18100000008434c1d01000000084353700100000006e2d1bd0100000002c120b2010000000be2b2aa0100000006762c048100000002c1120c0100000002c120b201000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,31,31],⟨[0],[1]⟩⟩,[(54314,.vote 3 4),(3194,.vote 6 7),(5402,.nested 3 4),(10514,.nested 6 7),(2918,.late 1 6),(18545,.late 1 8),(5112,.slope 5 6)],0x10000001090494e410000000f465f24a10000000e2a3999410000000e2a3999410000000beacd3fc1000000078d0eabc10000000a448b1ac100000006a74d88410000000505e4d7c10000000505e12e41000000047cc5b18100000001cb899a01000000028731270100000001cb82470100000001cb7af401000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,1],⟨[0],[]⟩⟩,[(24797,.height 8),(48499,.vote 6 7),(3619,.vote 7 8),(97,.gap 6 7),(22988,.nested 7 8)],0x10000001f18061d010000001dcf2d8b010000001bae272d010000001bae272d010000001844483d0100000014da694d0100000014da694d0100000011708a5d01000000117350d0010000000e0971e0010000000a9ccc7d010000000735b40001000000007563450100000000729cd20100000000678306010000001cdeb57c0100000019a8980f0100000019a8980f0100000016727aa201000000133c5d3501000000133c5d350100000010063fc8010000001009063b010000000cd2e8ce01000000099a04ee010000000666adf401000000000853590100000000058ce601000000000000000,0xc,3⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,2],⟨[0],[1]⟩⟩,[(30985,.gap 6 7),(34034,.nested 7 8),(34981,.late 1 9)],0x10000001f305987c10000001f773888a10000001cb4ae35010000001acdd1fa0100000017d86f988100000012fc30fc0100000012fc30fc010000000e1ff25f81000000113501e2810000000c6a589dc100000004677526810000000301b375010000000aeaeeee01000000075959fa0100000000363012010000001e4d3025a10000001ba5bddb0100000016e4974781000000122370b401000000122370b4010000000d624a2081000000109271ac810000000be2e070c100000003dffcf98100000002955351010000000a6376c10100000006ecf9d601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,3],⟨[0],[1]⟩⟩,[(12051,.gap 6 7),(42825,.nested 7 8),(45124,.late 1 9)],0x100000027c558dda100000025a8e2bd810000002485cd31c100000022212f5c410000001e487c3b01000000180b2b44410000001cadedb10100000016709cba4100000011cdda4d8100000010334bc3810000000f31272b410000000a4c9e5d81000000055338600100000003b8a9d60100000000838cc20100000021f40d67c10000001bf882d20100000015fcf83c410000001a9fbaa90100000014a430134100000010016da6810000000ea8a57d810000000de8474641000000094584d981000000040a587b0100000002b1905201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,5],⟨[0],[1]⟩⟩,[(32006,.gap 6 7),(33141,.nested 7 8),(34853,.late 1 9)],0x10000001eba03a5610000001c2bc18ea10000001a5e5728810000001c386d200100000017663b25410000001294092a810000001294092a810000000dc1d72fc100000011558a21c10000000c83582701000000041d733a4100000002def431810000000bb000260100000007eb5224010000000061f620010000001a4e9e800100000015ad679541000000110c30aa81000000110c30aa810000000c6af9bfc10000000ffeacb1c10000000b5d75c70100000003288bea41000000021b07f1810000000abb18d601000000072765e401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,7],⟨[0],[1]⟩⟩,[(32024,.gap 6 7),(33168,.nested 7 8),(34808,.late 1 9)],0x10000001e336648010000001c1c5ac3010000001a4f88e0010000001a4f88e0010000001758e7e4010000001287ce10010000001287ce10010000000db6b43c01000000114aeb04010000000c79d13001000000041480940100000002d79d88010000000ba73ef00100000007e41c7001000000005dd7700100000015b29e6c01000000111070500100000011107050010000000c6e423401000000100278fc010000000b604ae0010000000329e5fc01000000021beea8010000000abca4580100000007286d9001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,15],⟨[0],[1]⟩⟩,[(23331,.vote 7 8),(372,.successor 4),(372,.successor 5),(10122,.both 6 7),(21288,.nested 7 8),(6366,.late 1 7),(38149,.late 1 9)],0x10000002b91c085c100000028e57f63a100000026982aecc100000026982aecc100000021a939efc10000001d854685a10000001c14eaf6c100000017de2b0de100000017de23f8c100000012d7d2b1a10000000f131701210000000b4e52c8410000000c8fdfd681000000096be958d100000003c4cb4e0100000010548609c10000000c8fc923e10000000c8fc923e1000000096bd66ea100000005a71abe2100000003c4bc2c4100000005a71abe2100000003c4bc2c41000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,0,1,7,7,15,31,47,23],⟨[0],[1]⟩⟩,[(12191,.vote 3 4),(23962,.vote 6 7),(20803,.vote 7 8),(10761,.nested 3 4),(10761,.late 1 7),(10761,.late 1 8),(10761,.late 1 9)],0x100000020c595c3c10000001ed55a44a10000001d29f602c10000001d29f602c100000019db4e3c81000000120a1ec50100000017738e668100000010d63eda010000000fa25eef010000000e6e7f0401000000099eff580100000007373f820100000006035f970100000006035f97010000000267bfd6010000000dd48f0e81000000086b1f6d0100000007373f8201000000039b9fc1010000000267bfd6010000000267bfd601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,31],⟨[0],[1]⟩⟩,[(28552,.vote 3 4),(20567,.vote 6 7),(18373,.vote 7 8),(296,.successor 5),(8053,.both 7 8),(8349,.late 1 7),(15810,.late 1 9)],0x10000001a879e4f710000001914433ad100000017d46c827100000017d46c827100000015213ab5710000000fbad71b710000000fa9e72b710000000d101c82810000000ddd1901a10000000b325f2ca10000000776eaa06100000005992ed2610000000666304b1100000004aa53992100000001ddba46210000000688108d110000000599305a4100000002cc98f11100000001ddba462100000001ddbbce01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,47],⟨[0],[1]⟩⟩,[(24349,.vote 6 7),(37942,.vote 7 8),(179,.successor 4),(4873,.both 6 7),(7653,.nested 7 8),(25005,.late 1 9)],0x10000001bb0755e610000001a30193a8100000018e50f476100000018e50f4761000000161ec839610000001353622261000000133ee5fe610000001082de38b100000012175856a10000000f05d814e10000000ae1d18c1100000008e2d2b82100000006b396aa51000000062310594100000003e0e3b00100000004843b6ea100000003632d04e100000001210b582100000001b19f125100000001211654a1000000000000000,0x200000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,63],⟨[0],[1]⟩⟩,[(60018,.vote 3 4),(16096,.vote 6 7),(6929,.vote 7 8),(4163,.both 7 8),(4469,.late 1 7),(8325,.late 1 9)],0x10000000dddfbd0c10000000d1952ad010000000c6ff1c2c10000000c6ff1c2c10000000b01e7b4c10000000825d398c10000000825d398c100000006b7c98ac1000000076c2be26100000005fe21d46100000003dbb56ec100000002ff0972a1000000036d6743a1000000027f39001100000000ffa8eee100000002ff2707c100000000ffb794e100000000ffb7de01000000000000000,0x40000000000000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,95],⟨[0],[1]⟩⟩,[(61370,.vote 3 4),(15409,.vote 6 7),(13690,.vote 7 8),(4,.late 1 8),(9528,.late 1 9)],0x10000000cc852d8010000000c35cddd810000000bb79c64010000000bb79c64010000000aa6e5f001000000088579080100000008857908010000000774c294010000000774c2940100000006640c2001000000055355ac0100000004429f3801000000044264a0010000000331cb78010000000221325001000000000057e40100000000003a9801000000000000000,0x100000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,1],⟨[0],[]⟩⟩,[(33085,.height 9),(34951,.vote 8 9),(11949,.wait 7 8 7),(20015,.nested 8 9)],0x100000027a02579410000002681d45ac1000000235e6b2301000000235e6b23010000001f1cb0ccc10000001ac171a5e10000001b08e587a100000016c72b31610000001646778fc100000012807a136100000012bcfcae710000000e9b5372910000000e9b5411010000000baf76d1c100000008c3999281000000074daa547100000002ebdf140100000016be88b8e100000013f2bdeca100000013f2bdeca10000001126f320610000000e5b2854210000000f596937a10000000c8d9e6b610000000baf6ea24100000009bcdcd76100000009f95f7271000000074da5c09100000005d7b6d5010000000461c91fc100000002ebdb6a8100000002ebdc62c1000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,2],⟨[0],[1]⟩⟩,[(6887,.wait 7 8 7),(46184,.nested 8 9),(46930,.late 1 10)],0x10000003333f15141000000339c6697810000002fe4c3e0410000002d50190441000000295bc0dc4100000022d670228100000022cd3268f10000001c442f64f10000001c726404c100000015d6e58da100000015b1eea7610000000f3b671681000000173a94380100000011769b19010000000bb2a1fa0100000002046a2841000000002aafbc01000000329c482f810000002ef9fd564100000028865230410000002216595481000000220d1b9af10000001b997074f10000001bc7a514c100000015417e7ba1000000151c8795610000000ebb57e28100000016ba850401000000110be3c3010000000b5d42820100000001af0ab041000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,3],⟨[0],[1]⟩⟩,[(5967,.wait 7 8 7),(46157,.nested 8 9),(47877,.late 1 10)],0x1000000343d127ce1000000320235aee100000030d282da810000002e3e3adf010000002a2e993dc1000000238de382410000002385e1cf310000001ce1f832710000001d0a00b1c1000000165613aee100000016360ce2a10000000fa226ac010000001847334f01000000124e014f410000000c54cf4f81000000023a4ca64100000000626b50010000002eb534a281000000284280adc100000021d3009a4100000021cafee7310000001b584af2710000001b805371c100000014fd9c16e100000014dd954aa10000000e7ae4bc01000000171ff15f010000001157f507410000000b8ff8af810000000175760641000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,5],⟨[0],[1]⟩⟩,[(5985,.wait 7 8 7),(46140,.nested 8 9),(47874,.late 1 10)],0x1000000343e8852a100000030b9a2e5610000002e3fd63e2100000030d3dff8210000002a302b7521000000238fad4c810000002387a56a910000001ce3f0e7910000001d0c1851410000001658540a6100000016383482a10000000fa48fc38100000018451ca401000000124ca394010000000c542a8401000000023d0735c100000000633864010000002eb229d221000000284011812100000021d12f8a8100000021c927a8910000001b570f57910000001b7f36c14100000014fd0eac6100000014dcef24a10000000e7ae69781000000171b7378010000001154969a010000000b8db9bc010000000176966dc1000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,0,1,7,7,15,31,47,127,7],⟨[0],[1]⟩⟩,[(7695,.wait 7 8 7),(44885,.nested 8 9),(47420,.late 1 10)],0x100000033d3ae49a100000030fac5cf210000002e86fbd5a10000002e86fbd5a10000002a7b54456100000023f1b83d4100000023e764f6310000001d59a79e710000001d8d4801c100000016eae41be100000016c196ffa10000001048803601000000175763b50100000011a5ce3a410000000bf438bf810000000303b86a4100000000910dca0100000027a60f53610000002164fa3041000000215aa6e9310000001b157076710000001b4910d9c100000014ef33d8e100000014c5e6bca10000000e9556d80100000015a43a5701000000103b2bc1410000000ad21d2b8100000001e19cd641000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,15],⟨[0],[1]⟩⟩,[(7760,.wait 7 8 7),(44952,.nested 8 9),(47287,.late 1 10)],0x100000031e2ffca010000002f0c22ac610000002c9a1b75010000002c9a1b7501000000275137200100000023ce9e6f01000000214129b0010000001d39caed010000001d6ddaf40100000016ce9dd70100000016a4f76b01000000102f60ba01000000173733f601000000118acdff010000000bde68080100000002f0e6800100000000859c1a0100000021755ffa010000001b235a85010000001b576a8c0100000014fafb7c0100000014d15510010000000e9e8c6c0100000015a65fa801000000103cc7be010000000ad32fd40100000001e5ae4c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,23],⟨[0],[1]⟩⟩,[(8475,.wait 7 8 7),(43473,.nested 8 9),(48052,.late 1 10)],0x100000032e0bdc9b10000002ffe1e5a310000002d81f66db10000002d81f66db100000028232f11b100000022231e17d100000024ed4793410000001e578ec6810000001c2287f49100000017e3f39cb100000017b676c37100000011377c63510000001525207f8100000011efc355410000000c4c83498100000003de8df091000000010603320100000020922000f10000001a7f68cd31000000148ecf3c6100000014615263210000000e65599c010000000f60bb58410000000a407ce58100000002126e5b41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,31],⟨[0],[1]⟩⟩,[(8573,.wait 7 8 7),(43522,.nested 8 9),(47905,.late 1 10)],0x1000000323dd239610000002f5d753e010000002ce33f86610000002ce33f86610000002788acd36100000022093296b10000002265756f010000001e422de5810000001c0d1bf37100000017d2d2a99100000017a4cf28d10000001129f30cb100000014fe931d0100000011d0921a810000000c33fac50100000003d833d2f100000000facc1a010000001a8cf26d51000000149afd3e61000000146cf9bda10000000e6f83ae810000000f5d93d9810000000a3e6291010000000218908ec1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,47],⟨[0],[1]⟩⟩,[(27829,.vote 8 9),(14192,.nested 8 9),(20509,.late 1 8),(2769,.late 1 9),(34701,.late 1 10)],0x10000003cfade02a1000000397fa73f8100000036801321a100000036801321a100000030054840a1000000296dd2550100000029be17a60100000023434cc50100000022f43322c10000001d08626e010000001d00f4930100000016ebac060100000016ebac060100000012562338010000000dc09a6a010000000b75d60301000000049588ce0100000012562338010000000f47c804010000000b75d60301000000092b119c0100000006e04d3501000000049588ce01000000049588ce01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,63],⟨[0],[1]⟩⟩,[(27510,.vote 8 9),(16109,.nested 8 9),(20136,.late 1 8),(36245,.late 1 10)],0x10000003b5884251100000037f5dd9b31000000350b715e11000000350b715e110000002ebe5e97110000002841bedfc100000028c6e31a410000002279d05341000000214e3ecfa10000001c813ca6c10000001c5ad395210000001680f943e1000000159a8b17810000001200c93e410000000d809679810000000b407a5801000000048030f0010000000f00a9d6c10000000b407eebe100000006c04ee6410000000480349981000000048030f001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,95],⟨[0],[1]⟩⟩,[(19147,.vote 7 8),(21233,.vote 8 9),(13249,.nested 8 9),(16561,.late 1 8),(29810,.late 1 10)],0x1000000307dfc58c10000002db533bea10000002b4f4cffc10000002b4f4cffc100000026209da6c100000020f1ee4dc100000022cbbeb0c10000001d9d0f57c10000001bc33ef4c1000000186e5ffec10000001b454ea92100000015b7dbab610000001165e042c10000000e11014cc10000000b1ae5fb81000000094111ef0100000003b3a0c6010000000ece8c3fc10000000b1ae9a50100000003b3a46f8100000003b3a0c601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,127],⟨[0],[1]⟩⟩,[(25122,.vote 3 4),(14190,.vote 7 8),(16750,.vote 8 9),(9764,.nested 8 9),(12205,.late 1 8),(21969,.late 1 10)],0x100000023bcb8c10100000021af6c0fc10000001feafee7010000001feafee7010000001c19450d0100000018478b330100000019a4bb4a0100000015d30170010000001475d1590100000012014796010000001390bc54010000001004d8e5010000000cd25da5010000000a5dd3e201000000082f208a0100000006d1f0730100000002ba602e01000000082f208a0100000002ba602e0100000002ba602e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,175],⟨[0],[1]⟩⟩,[(43845,.vote 6 7),(21510,.late 1 9),(30266,.late 1 10),(4378,.slope 8 9)],0x100000036f892200100000033dcb48801000000312f3f6001000000312f3f60010000002b65eca001000000259c99e001000000259c99e0010000001fd34720010000001fd34720010000001a09f4600100000018424ede010000001278fc1e0100000014b303da0100000011a839bc010000000d3e2b4d0100000008adfc200100000005c952c0010000000b92a5800100000008adfc200100000005c952c001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,191],⟨[0],[1]⟩⟩,[(45802,.vote 6 7),(19410,.late 1 9),(29662,.late 1 10),(5126,.slope 8 9)],0x10000003419a1980100000031275466010000002e9dab88010000002e9dab88010000002921b5780100000023a5bf680100000023a5bf68010000001e29c958010000001e29c9580100000018add3480100000016cf67b201000000115371a20100000015d08b8e010000001054957e010000000c47434b010000000839f11801000000057bf610010000000839f11801000000057bf61001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,255],⟨[0],[1]⟩⟩,[(61318,.vote 3 4),(11290,.vote 8 9),(13696,.late 1 9),(13696,.late 1 10)],0x10000002024c280010000001e7fb560010000001d151180010000001d151180010000001a0560800100000013e5fe800100000013e5fe800100000010d64d800100000010d64d80010000000dc69c80010000000dc69c80010000000ab6eb80010000000f4e7500010000000c3ec40001000000092f1300010000000497898001000000030fb10001000000030fb10001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,127,383],⟨[0],[1]⟩⟩,[(54526,.vote 7 8),(177,.wait 7 8 7),(45296,.late 1 10)],0x1000000379b6ffde100000034e32d93e1000000328b822de1000000328b822de10000002d7b945de1000000286ba68de10000002870b6f0e10000002360c920e1000000235c3257c10000001e5154eac10000001e55ebb3e10000001946777dc1000000193b63840100000014308617010000000f25a8aa010000000a360393810000000a1fdba001000000000b13f9c1000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,0,1,7,7,15,31,47,127,511],⟨[0],[1]⟩⟩,[(100000,.late 1 10)],0x10000006fc23ac00100000069c118e401000000649534e001000000649534e00100000059682f00010000004e3b2920010000004e3b292001000000430e234001000000430e23400100000037e11d600100000037e11d60010000002cb417800100000037e11d60010000002cb4178001000000218711a001000000218711a001000000165a0bc001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,175],⟨[0],[1]⟩⟩,[(16839,.vote 6 7),(5747,.gap 6 7),(32960,.late 1 7),(44454,.late 1 9)],0x100000045db14d90100000041352038c10000003d343fc7010000003d343fc701000000348d6ab5010000002be695a3010000002be695a301000000233fc0910100000027932b1a010000001eec56080100000011f2166d010000000d9eabe4010000001ec40b1701000000173c23638100000009efada4010000000cfa3f9b0100000008a6d51201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,191],⟨[0],[1]⟩⟩,[(54150,.vote 6 7),(194,.gap 6 7),(45656,.late 1 9)],0x100000032f5a29e010000003037d795010000002ddb6816010000002ddb68160100000028c12d8e0100000023a6f3060100000023a6f306010000001e8cb87e010000001e9245640100000019780adc010000001458436e010000000f4395cc010000000f6a7016010000000a4aa8a8010000000a34751001000000000b19cc01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,47,255],⟨[0],[1]⟩⟩,[(27999,.vote 6 7),(6939,.nested 0 1),(6939,.gap 6 7),(58122,.late 1 9)],0x10000003c859915810000003ce8d160c100000037f707ba010000003669fa38010000003178257c010000002b249b6f010000002996026b010000002317202d01000000256c3ff2010000001ead1f2b8100000017a7f4b50100000011ef9938010000001c4f1d3b010000001509b43c010000000cfdc47c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,63,1],⟨[0],[]⟩⟩,[(29488,.height 8),(42024,.vote 7 8),(10650,.wait 6 7 6),(17839,.nested 7 8)],0x10000001fa29594510000001ea36535d10000001bd754d5110000001bd754d511000000180c1415d1000000144d33db81000000142c327901000000107d86668100000010b37530010000000d04c91d810000000a6a3919c100000007cfab48810000000682669261000000029a8fa601000000129dc75651000000101fce6a11000000101fce6a110000000da1d57dd10000000b303d16810000000b0f3bb40100000008add7748100000008e3c63e01000000068261fe8100000003e7d1fac1000000029a8bfc81000000029a8f3581000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,31,63,2],⟨[0],[1]⟩⟩,[(8504,.wait 6 7 6),(45056,.nested 7 8),(46440,.late 1 9)],0x10000002cd77a29010000002d334c0a01000000298a3771010000002705af710100000023174ab9010000001ca09047810000001cabf97401000000164fdf150100000016223a63010000000fc620040100000010ce1020010000000b4e70900100000002b2a1e201000000004f3170010000002b7fbc220100000027fe40410100000021b2ec41010000001b63ca87810000001b6f33b401000000153ab20d01000000150d0d5b010000000ed88bb40100000010081488010000000ab00db00100000002143f0201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,63,3],⟨[0],[1]⟩⟩,[(7735,.wait 6 7 6),(44884,.nested 7 8),(47381,.late 1 9)],0x10000002dda332ea10000002ba268b3410000002a702bf62100000027ee19d82100000023e38e18210000001d537a8df10000001d5ddb928100000016e5ffbda100000016bc7bab6100000010449fd681000000119cd441010000000bed8338010000000301e00841000000008ee1260100000027a5c63821000000216098ed210000001b17f5f5f10000001b2256fa8100000014f1ebb8a100000014c867a6610000000e97fc64810000001037a162010000000acfc0ec0100000001e41dbc41000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,31,63,5],⟨[0],[1]⟩⟩,[(7705,.wait 6 7 6),(44911,.nested 7 8),(47383,.late 1 9)],0x10000002dd698bf810000002a5da49e4100000027ea580ae10000002a6ccd096100000023dfef15210000001d4f9ee4110000001d59f59a8100000016e1c5132100000016b86a3961000000104039b201000000119eb97bc10000000bee4ca28100000002fd22efc1000000008d72f00100000027a98e5961000000216369dd210000001b19d324110000001b2429da8100000014f2b2cb2100000014c957f1610000000e97e0e201000000103d1a23c10000000ad366c28100000001e23d0fc1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,63,7],⟨[0],[1]⟩⟩,[(7720,.wait 6 7 6),(44949,.nested 7 8),(47332,.late 1 9)],0x10000002d23ad2a010000002a4c1ef88100000027d97f3e0100000027d97f3e0100000023d0d165c10000001d41af71810000001d4c0b4f0100000016d5150a4100000016aba594410000001034af4f810000001194c851410000000be5f9498100000002f3e3da0100000000885b3a01000000216b36e0c10000001b204289810000001b2a9e670100000014f7d5bf4100000014ce6649410000000e9b9da181000000103fe440410000000ad542d58100000001e32d6601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,63,15],⟨[0],[1]⟩⟩,[(9488,.gap 6 7),(43130,.nested 7 8),(47382,.late 1 9)],0x10000002c1eab8c0100000029465899c100000026d30f6a0100000026d30f6a0100000021877348010000001dd72900010000001b6e2e390100000017570f7a8100000017570f7a8100000010d6f5f50100000011453d28810000000bd497d30100000003d6c2ea0100000000f34d28010000001a38b42601000000143241348100000014324134810000000e2bce43010000000ee4fc448100000009edfd8301000000021ee86001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,63,23],⟨[0],[1]⟩⟩,[(16993,.vote 7 8),(24865,.nested 3 4),(12920,.nested 7 8),(16150,.late 1 7),(29071,.late 1 9)],0x1000000285ea6c6c100000025a78b7de10000002350de47c10000002350de47c10000001ef4eef58100000014fb8abf0100000023398c6e8100000016dcdef601000000112f47d201000000120cb1f3010000000e7095af010000000ad4721801000000090658f981000000039c2aea010000001696f63b810000000c085e3801000000090646aa01000000056a2a6601000000039c1c4401000000039c1c4401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,63,31],⟨[0],[1]⟩⟩,[(27048,.vote 7 8),(23378,.nested 3 4),(47,.successor 5),(1291,.both 6 7),(11580,.nested 7 8),(11845,.late 1 7),(24811,.late 1 9)],0x10000001fd64d0ad10000001da2d988d10000001bbd907ad10000001bbd907ad1000000184c0a505100000010495eb7010000001d04dd452100000012bae394110000000d4ee92e510000000ec9799c310000000bd45c69f100000008df4d71e10000000764b3a65100000002f5157a0100000009dba326110000000764c3eb31000000046fa6b8f100000002f5227de100000002f513d7e1000000000000000,0x1000000,6⟩,
  ⟨⟨[0,0,1,7,7,15,31,63,47],⟨[0],[1]⟩⟩,[(37779,.vote 3 4),(15796,.vote 6 7),(11638,.vote 7 8),(6597,.both 6 7),(10554,.nested 7 8),(17636,.late 1 9)],0x1000000137bf184a1000000126cdad32100000011835f98a100000011835f98a10000000f8acdaca10000000b99a9d4a10000000b99a9d4a100000009aef745b10000000ba7884fc1000000097f382a6100000005a214b39100000004bf9cf72100000003f514612100000001953c3c01000000061d357dc100000004bf8376610000000195247f2100000001953a7821000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,31,63,63],⟨[0],[1]⟩⟩,[(24687,.vote 3 4),(18942,.vote 6 7),(12190,.vote 7 8),(14727,.nested 3 4),(6545,.nested 7 8),(8182,.late 1 7),(14727,.late 1 9)],0x100000015a010aa81000000143fec68a10000001310a223810000001310a2238100000010ea898dc10000000b56a11ec100000012beac15410000000c11e221c10000000a0ee9db410000000af8fb1f0100000006f30513c1000000057c7d8f81000000049271ca0100000001d42d8401000000057c72930100000001d422878100000001d42d8401000000000000000,0x200000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,0,1,7,7,15,31,63,95],⟨[0],[1]⟩⟩,[(49301,.vote 3 4),(3305,.vote 7 8),(15798,.nested 3 4),(15798,.late 1 8),(15798,.late 1 9)],0x10000001c78a455810000001a92f8390100000018f0ac518100000018f0ac518100000015d9b34e010000000f01de110100000017ccf695810000000fdb088c810000000c23c943010000000c23c943010000000c8257ce010000000961c1da81000000054bf406010000000387f80401000000054bf406010000000387f80401000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,31,63,127],⟨[0],[1]⟩⟩,[(59235,.vote 3 4),(13588,.nested 3 4),(13588,.late 1 8),(13588,.late 1 9)],0x1000000182bb24b010000001689f7240100000015222f530100000015222f53010000001279dcba010000000cb7d46e81000000143273be010000000d5d0d10010000000a1fb490010000000a1fb490010000000aa14a64010000000797c76c01000000048e447401000000030982f801000000030982f801000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,31,63,191],⟨[0],[1]⟩⟩,[(20166,.vote 6 7),(12907,.wait 6 7 6),(19951,.late 1 7),(46976,.late 1 9)],0x10000003daf941da100000039aad273010000003634c820a10000003634c820a10000002eb9fc23a1000000273f3026a1000000273f3026a10000001fe7076c4100000023707757a10000001c184e9d4100000010ac28ed010000000cdd701e0100000016a4c459910000000a7ffd0001000000079d6ce141000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,63,255],⟨[0],[1]⟩⟩,[(50413,.vote 3 4),(4359,.nested 0 1),(4359,.nested 3 4),(4359,.gap 6 7),(36510,.late 1 9)],0x1000000263edb59c1000000267d35b581000000236213cc410000002268a742410000001f6cb22381000000171e29ce01000000195ffeda810000001413a7f401000000136d5f980100000010523ce8010000000edc1a19010000000b444124010000000d371a380100000008291e7401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,95],⟨[0],[1]⟩⟩,[(23358,.vote 5 6),(23358,.wait 5 6 5),(2188,.late 1 6),(51096,.late 1 8)],0x10000002d07a9664100000029d49dbcc1000000271331ba41000000271331ba41000000211eba0e410000001b68f19a810000001e0522e041000000184f5a6c810000000f02a3d2010000000be90ca401000000160692fba10000000b6bbc900100000006331f6c81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,31,127],⟨[0],[1]⟩⟩,[(6829,.height 0),(67748,.vote 3 4),(25422,.late 1 8)],0x10000001991f69a010000001991f3b8c100000016baa2500100000016baa2500100000013e34e06010000000e34a572010000000e34a572010000000b5d5128010000000b5d5128010000000885fcde010000000885fcde0100000005aea89401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,1],⟨[0],[]⟩⟩,[(30620,.height 7),(1338,.vote 4 5),(38459,.vote 6 7),(11059,.wait 4 5 4),(18524,.nested 6 7)],0x10000001e25e989d10000001d1cec9fd10000001a355f80d10000001a355f80d100000016628321710000001312007fe10000000ec11809010000000c0cf48901000000109bb7f5110000000a9537920100000006c25ede9100000002b4238001000000111c3c56a10000000e85c40da10000000e85c40da10000000c0cf96e410000000ab2e7ae4100000006a4ad8901000000054a9bc90100000009d95f3511000000052cf0920100000002b4286541000000000000000,0x800,4⟩,
  ⟨⟨[0,0,1,7,7,15,47,2],⟨[0],[1]⟩⟩,[(32894,.wait 4 5 4),(33051,.nested 6 7),(34055,.late 1 8)],0x100000019112d3ba10000001954b448a100000016a5743f0100000014cca7de810000001243025a01000000113564bec1000000081d044f01000000070f66b3c100000016281078c100000009aee3f281000000087da8e481000000003973080100000018357520a100000015a2ee9b01000000115d363a01000000106c5222c10000000770ab3701000000067fc71fc1000000159870e4c1000000093bfde281000000080ac2d481000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,3],⟨[0],[1]⟩⟩,[(15814,.vote 6 7),(9671,.wait 4 5 4),(23208,.nested 6 7),(8760,.late 1 5),(42546,.late 1 8)],0x10000002af8f592f100000027d97cedc100000025d83fcb81000000254d540031000000205166d7510000001cd10e056100000016b1733d01000000125ee46e0100000018507397510000000f210624010000000ace5545510000000452877c01000000167da41a21000000125efc73410000000fd977916100000009b9dcc901000000079091b8010000000d8220e151000000067bf72c010000000452898841000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,5],⟨[0],[1]⟩⟩,[(14736,.vote 6 7),(10200,.wait 4 5 4),(23693,.nested 6 7),(8261,.late 1 5),(43111,.late 1 8)],0x10000002ac6aedbc100000027bfef23010000002517d3338100000025a8723301000000201ee622410000001d01e7b6c100000016d7288f0100000012801a0441000000188cf3efe10000000f4cde81810000000ad9c0010100000004571b5c0100000016a03dcb41000000127ff00c810000000ffc95a2c100000009d1d67b0100000007a6559e410000000db32f89e1000000069ea7c981000000045717d801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,7],⟨[0],[1]⟩⟩,[(13856,.vote 6 7),(10893,.wait 4 5 4),(24212,.nested 6 7),(7456,.late 1 5),(43583,.late 1 8)],0x10000002a75ac8f910000002765231af100000024c16fc29100000024c16fc2910000001fd79c12f10000001d0b98de2100000016ddda6d01000000128968380100000018b1452df10000000f6c9cba010000000ad306dff100000004546ae20100000012897ab9c1000000100e58382100000009e099c70100000007b65d03010000000dde39f8f100000006c3c6f6010000000454676ac1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,15],⟨[0],[1]⟩⟩,[(12256,.vote 6 7),(17564,.both 4 5),(8137,.successor 5),(21594,.nested 6 7),(40449,.late 1 8)],0x100000023ea3a5bc1000000217c792c610000001f64f908c10000001f64f908c10000001b04a6f0810000001a9f24e0a100000011b045d50100000010c9b74741000000150505b6c10000000c973c50c10000000a8939e1610000000436e44a010000000e0c6b048100000006526f65010000000a894309210000000436eb9d010000000436e39d81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,23],⟨[0],[1]⟩⟩,[(11386,.vote 3 4),(46563,.vote 4 5),(25130,.vote 6 7),(8461,.late 1 7),(8461,.late 1 8)],0x100000012e96c4c0100000011e54f3c41000000110547de01000000110547de010000000f212370010000000b58da94010000000974b62601000000079091b801000000069e7f810100000005ac6d4a0100000002d636a50100000001e4246e0100000003c848dc0100000002d636a50100000001e4246e01000000000000000,0x400000000,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,31],⟨[0],[1]⟩⟩,[(15313,.vote 3 4),(45577,.vote 4 5),(23337,.vote 6 7),(7886,.late 1 7),(7886,.late 1 8)],0x100000011a067c80100000010adf809810000000fdd2a34010000000fdd2a34010000000e19eca0010000000a9371780100000008d033e401000000070cf65001000000062b5786010000000549b8bc0100000002a4dc5e0100000001c33d940100000002a4dc5e0100000001c33d9401000000000000000,0x100000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group47 : List Query := [
  ⟨⟨[0,0,1,7,7,15,47,47],⟨[0],[1]⟩⟩,[(12364,.vote 4 5),(5454,.vote 6 7),(27394,.wait 4 5 4),(27394,.late 1 7),(27394,.late 1 8)],0x10000002c100e82c100000028c5e4854100000025f08f36c100000025f08f36c1000000201a93ea810000001d0ad4448100000013488d53010000001038cdad010000001d545844410000001038cdad010000001006883d61000000061f7f4c010000001006883d61000000061f7f4c0100000006b2874b81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,63],⟨[0],[1]⟩⟩,[(49042,.vote 4 5),(19032,.vote 6 7),(1817,.gap 4 5),(15055,.late 1 7),(15055,.late 1 8)],0x10000001dad21b9010000001bde4d1bc10000001a4fad7f010000001a4fad7f0100000016f239450100000013c8c12601000000103750d1010000000d0dd8b2010000000c970737010000000a185cae010000000574268d01000000035d743a01000000035d743a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,111],⟨[0],[1]⟩⟩,[(2235,.vote 4 5),(31600,.wait 4 5 4),(66165,.late 1 8)],0x10000003849840901000000345078e22100000030e4851a0100000030e4851a0100000029d453bd0100000025f76a1e010000001a60babb010000001683d11c0100000026b3a4bd01000000162efccd010000001c24b48a810000000ec9fdde0100000007b9c5c401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,47,127],⟨[0],[1]⟩⟩,[(39249,.vote 4 5),(5855,.nested 0 1),(5855,.wait 4 5 4),(49041,.late 1 8)],0x10000002dca0f67a10000002e1dccb34100000029f1c4a52100000028a2be0b2100000024866816410000001fb2d860410000001970d52801000000149d45720100000017b65c6ed1000000107139090100000011dfac8b410000000af6260601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,1],⟨[0],[]⟩⟩,[(51464,.height 7),(48536,.nested 6 7)],0x100000032686a46010000002fb21a22010000002b4cdc9c010000002b4cdc9c0100000024314ef2010000001d15c148010000001d15c1480100000015fa339e0100000015fa339e010000000edea5f40100000000a78aa0010000002f767a760100000028aeb21c0100000028aeb21c0100000021e6e9c2010000001b1f2168010000001b1f2168010000001457590e010000001457590e010000000d8f90b401000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,7,7,15,63,2],⟨[0],[1]⟩⟩,[(49235,.nested 6 7),(50765,.late 1 8)],0x10000002e3f09c3210000002ea31a74e10000002aa2dfc38100000027e28fcf01000000239651d2410000001c89c3e1010000001c89c3e101000000157d35efc1000000157d35efc10000000e70a7fe8100000000578c1c010000002d1923f6e10000002944af53810000002263e770410000001b831f8d010000001b831f8d0100000014a257a9c100000014a257a9c10000000dc18fc681000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,3],⟨[0],[1]⟩⟩,[(48620,.nested 6 7),(51380,.late 1 8)],0x10000002eeccaa8810000002c84e449810000002b386f1e010000002880eb5c01000000241eaee1010000001d04eea4010000001d04eea40100000015eb2e670100000015eb2e67010000000ed16e2a01000000009dedb00100000028c0b85e0100000021f5eef9010000001b2b2594010000001b2b25940100000014605c2f0100000014605c2f010000000d9592ca01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,5],⟨[0],[1]⟩⟩,[(48639,.nested 6 7),(51361,.late 1 8)],0x10000002ee76c73a10000002b23fd92a1000000287c06eb010000002b33d04181000000241a7863410000001d012085010000001d0120850100000015e7c8a6c100000015e7c8a6c10000000ece70c881000000009bc10c0100000028c4cc118100000021f954b9410000001b2ddd61010000001b2ddd610100000014626608c100000014626608c10000000d96eeb081000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,7],⟨[0],[1]⟩⟩,[(47312,.nested 6 7),(52688,.late 1 8)],0x10000002fb52280010000002c8b40220100000029d1b8100100000029d1b810010000002540b47c010000001e0ae330010000001e0ae3300100000016d511e40100000016d511e4010000000f9f40980100000001339e0001000000210c0b7c010000001a700930010000001a7009300100000013d406e40100000013d406e4010000000d38049801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,15],⟨[0],[1]⟩⟩,[(33006,.vote 6 7),(20613,.nested 6 7),(46380,.late 1 8)],0x10000002b9428900100000028cb3c8b810000002665374c010000002665374c0100000021364608010000001ccbe979010000001ba50a6981000000170988ad41000000170988ad41000000114727e18100000005c2664a010000000b84b69b0100000008a388f44100000008a388f44100000005c25b4d81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,23],⟨[0],[1]⟩⟩,[(35368,.vote 6 7),(15207,.nested 3 4),(15207,.nested 6 7),(34217,.late 1 8)],0x10000001e97b8a7810000001c89c2c1210000001ac4c3dc810000001ac4c3dc81000000175e93eac10000000fef0cc161000000197e59d98100000010feefb8c10000000cbf3f3c410000000cbf361481000000043fc2cc010000000cbf117581000000065f88bac1000000043fb07c81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,31],⟨[0],[1]⟩⟩,[(44594,.vote 3 4),(20268,.vote 6 7),(8268,.nested 3 4),(8268,.nested 6 7),(18602,.late 1 8)],0x100000010a19a4a010000000f83aa54410000000e8d652c010000000e8d652c010000000cb453370100000008a97a8f810000000d65cb5801000000093d59c90100000006edfa2f0100000006ee018201000000024f50f40100000003770f6701000000024f5f9a01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,7,7,15,63,47],⟨[0],[1]⟩⟩,[(48826,.vote 4 5),(12731,.vote 6 7),(1442,.gap 4 5),(11385,.nested 6 7),(25616,.late 1 8)],0x100000019eb0166c1000000186140f0c1000000170e2036c1000000170e2036c100000014313f06c1000000117d9f5cc10000000e777ca6c10000000bc3dcfcc10000000d0bc03241000000098aed6781000000032e4dea010000000517fd6941000000032e519381000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,1],⟨[0],[]⟩⟩,[(24799,.height 8),(40166,.vote 6 7),(10477,.nested 6 7),(24559,.nested 7 8)],0x10000001d1fa776010000001bc055b78100000019aa7d49c100000019aa7d49c10000001635531d8100000012c028f14100000012c028f1410000000f4afec5010000000f4afec5010000000c20c48e8100000004a0904a810000000308d6d981000000000dbba0010000001cd41f86010000001965d329c10000001965d329c100000015f786cd8100000012893a714100000012893a71410000000f1aee15010000000f1aee15010000000bf791ae810000000485190a8100000002ed5f9981000000000000000,0x2,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated47 : group47.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group48 : List Query := [
  ⟨⟨[0,0,1,7,7,15,63,63,2],⟨[0],[1]⟩⟩,[(33445,.nested 6 7),(32738,.nested 7 8),(33817,.late 1 9)],0x100000021a8df308100000021ea75fbe10000001f4099afc10000001d6c478cc10000001a8eed834100000015dd4156c100000015dd4156c1000000112b952a41000000112b952a410000000d69209d81000000022759050100000009d3a79181000000003dbdaa010000002096e2d4e10000001e0be55dc1000000197918064100000014e64aaec100000014e64aaec100000010537d574100000010537d57410000000cafe79f8100000001abddb10100000009582c3d81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,3],⟨[0],[1]⟩⟩,[(33552,.nested 6 7),(32286,.nested 7 8),(34161,.late 1 9)],0x10000002214a00741000000207afd35210000001f9da98a010000001dcfcead010000001ae5617881000000162d196701000000162d1967010000001174d155810000001174d155810000000dac84d001000000025bfd95010000000a36671c01000000006b49d2010000001d853870010000001902954781000000147ff21f01000000147ff21f010000000ffd4ef6810000000ffd4ef6810000000c6aa75a01000000018569f101000000095fd37801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,5],⟨[0],[1]⟩⟩,[(33577,.nested 6 7),(32282,.nested 7 8),(34141,.late 1 9)],0x1000000220d1f40810000001f8ce15ce10000001dc8e40bc10000001f96b042c10000001adf020041000000162753bdc1000000162753bdc1000000116fa57b41000000116fa57b410000000da8208b8100000002587161010000000a365c1f81000000006a5f72010000001d82d308c10000001900547f41000000147dd5f5c1000000147dd5f5c10000000ffb576c410000000ffb576c410000000c690235810000000183b27d0100000009619d3b81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,7],⟨[0],[1]⟩⟩,[(33597,.nested 6 7),(32302,.nested 7 8),(34101,.late 1 9)],0x1000000218bcbf3c10000001f7f9e84e10000001dbc28c4c10000001dbc28c4c10000001ad3905041000000161ce266c1000000161ce266c10000001166347d410000001166347d410000000d9fd485810000000251dccf010000000a30ec85810000000066f08a01000000190455e3410000001481203ec10000001481203ec10000000ffdea9a410000000ffdea9a410000000c6b02e7810000000183fbbb0100000009630b7181000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,15],⟨[0],[1]⟩⟩,[(32233,.nested 6 7),(32190,.nested 7 8),(35577,.late 1 9)],0x100000022505ed401000000202d813fa10000001e568119010000001e568119010000001a5ca35e010000001795c2810100000015c947340100000012b5a71f8100000012b5a71f810000000ebc1820c1000000032ec898410000000a85185f8100000000c1ce420100000014ad62cfc1000000102e2e8f41000000102e2e8f410000000c9586b18100000001ca056b0100000009017bdb81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,23],⟨[0],[1]⟩⟩,[(12536,.vote 6 7),(19951,.vote 6 8),(4031,.vote 7 8),(14107,.nested 7 8),(17634,.late 1 7),(31741,.late 1 9)],0x100000031663f45210000002e6f49c0810000002be19df8210000002be19df821000000265cfcab2100000020a5e8060100000021a228bea10000001bb8a0c1610000001aeed360e100000015cf18c4210000000a8789ada10000000bd313a40100000003f1068c0100000013b515bf810000000fc41108410000000bd30c510100000003f102e28100000003f1068c01000000000000000,0x20,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,31],⟨[0],[1]⟩⟩,[(23160,.vote 6 7),(14070,.vote 7 8),(13949,.nested 7 8),(17436,.late 1 7),(31385,.late 1 9)],0x100000032850f57a10000002f969dd8c10000002d1047a8a10000002d1047a8a1000000279b7ff9a100000022161765010000002247fa15e10000001d36f7c8a10000001c6f6d0521000000175e6ab7e10000000bb11a218100000009be3d640100000003e5b228010000000f96d1c7c10000000bb11dcb0100000003e5b5d18100000003e5b22801000000000000000,0x20,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,47],⟨[0],[1]⟩⟩,[(24293,.vote 6 7),(15154,.vote 7 8),(13456,.nested 7 8),(16820,.late 1 7),(30277,.late 1 9)],0x1000000309ffa21010000002dcc08aca10000002b5c8566010000002b5c856601000000261910ab0100000020e5a6620100000020b5870c010000001b721251010000001c328fa901000000168edc42010000000b477574010000000966311b8100000003c2815e010000000f09cae0010000000b4758280100000003c272b80100000003c272b801000000000000000,0x20,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,63],⟨[0],[1]⟩⟩,[(26527,.vote 6 7),(17685,.vote 7 8),(10718,.nested 7 8),(15916,.late 1 7),(2519,.late 1 8),(26634,.late 1 9)],0x10000002e3ae4aa810000002b861f82a1000000293175738100000029317573810000002428063c810000001f1e9705810000001f1e9705810000001a1527ce810000001a1527ce81000000155861d6010000000aac30eb0100000008e4cd5401000000038eb888010000000aac383e01000000038ebfdb01000000038eb88801000000000000000,0x20,5⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,1],⟨[0],[]⟩⟩,[(33293,.height 9),(34543,.vote 8 9),(12024,.wait 7 8 7),(20141,.nested 8 9)],0x100000027e8e1808100000026c8c2f50100000023a04d03c100000023a04d03c10000001f57b887010000001b0f240a410000001b0f240a4100000016c68f8d8100000016c68f8d81000000129e3fb1c10000000eb2d31a610000000bc2467e4100000008d1b46981000000075965e68100000002f090400100000017bdc8208100000014ed7bc3c100000014ed7bc3c1000000121d2f67010000000f4ce30a410000000f4ce30a410000000c7c96ad810000000c7c96ad8100000009cc8ef1c100000007596a7a610000000468ddde4100000002f093e98100000002f08e1201000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,2],⟨[0],[1]⟩⟩,[(6469,.nested 7 9),(43152,.nested 8 9),(50378,.late 1 10)],0x100000036cffbce210000003740e655c100000033430875c1000000307d32ee410000002c3eca3401000000253a8bf241000000253a8bf2410000001e364db0810000001e364db08100000017320f6ec1000000102dd12d010000001281ff3f010000000c651a7401000000022554a981000000002b50de01000000363d0121c10000003254cbb0c10000002b6635de010000002477a00b410000002477a00b410000001d890a38810000001d890a3881000000169a7465c10000000fabde93010000001215b514010000000c0e78b80100000001ceb2ed81000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,3],⟨[0],[1]⟩⟩,[(5683,.nested 7 9),(43385,.nested 8 9),(50932,.late 1 10)],0x1000000377f7f2401000000352015d50100000033dcc35181000000311ed6ef810000002ccca0048100000025bc7cb78100000025bc7cb7810000001eac596a810000001eac596a81000000179c361d81000000108c12d08100000013395a55410000000cf4747381000000026bcc3681000000006aa8b00100000031922389810000002ab754948100000023dc859f8100000023dc859f810000001d01b6aa810000001d01b6aa810000001626e7b5810000000f4c18c081000000122eb49d410000000c1f23138100000001967ad681000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,7,7,15,63,63,127,5],⟨[0],[1]⟩⟩,[(5701,.nested 7 9),(43359,.nested 8 9),(50939,.late 1 10)],0x10000003783c9c60100000033c5560d610000003122f59f8100000033e0c4b5810000002cd07cc98100000025c034dd8100000025c034dd810000001eafecf1810000001eafecf181000000179fa50581000000108f5d19810000001338b589c10000000cf44fd481000000026ecd4181000000006b846a0100000031916c6e810000002ab6e6b78100000023dc61008100000023dc6100810000001d01db49810000001d01db498100000016275592810000000f4ccfdb81000000122bea80c10000000c1d4700810000000197c46d81000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated48 : group48.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [0,0,1,7,7,15,15,63,1,0,0,0,0] [0,0,1,7,7,15,63,63,127,5,0,0,0] 10 .many := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated37) (Vetted.join (Vetted.all validated38) (Vetted.all validated39))) (Vetted.join (Vetted.all validated40) (Vetted.join (Vetted.all validated41) (Vetted.all validated42)))) (Vetted.join (Vetted.join (Vetted.all validated43) (Vetted.join (Vetted.all validated44) (Vetted.all validated45))) (Vetted.join (Vetted.all validated46) (Vetted.join (Vetted.all validated47) (Vetted.all validated48)))))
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
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H4_R1_H3_R1.H4 := by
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
