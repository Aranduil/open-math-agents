import OMAReductions.R_wp_1_3_2_3_conjecture_R4_H3_R1_H4_R1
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
def tree0 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,7,7,23,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,23,39],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,23,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,23,55],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,23,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,23,87],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,23,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,23,119],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,23,127],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,0,1,1,7,7,31,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,31,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,31,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,31,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,31,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,31,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,31,9],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,31,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,31,13],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,31,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,31,23],true⟩ [⟨[],[0]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.split [.reserve,.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [0,0,1,1,7,7,23,31,39,159,0,0,0] [0,0,1,1,7,7,31,23,0,0,0,0,0] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,0,1,1,7,7,23,31],⟨[],[0]⟩⟩,[(11317,.height 7),(6075,.height 8),(39045,.vote 2 3),(27079,.vote 4 5),(3092,.vote 6 7),(7733,.vote 7 8),(5659,.both 6 7)],0x100000012822e8621000000109097b6210000000ee868de310000000cf6d20e310000000cf6d20e310000000af8216dc10000000e9f00e6210000000abbd346210000000abbd3462100000008d622df1100000007fc7e0231000000074eaf613100000007f5eef5f1000000055690d7f100000004c096d2e10000000412c831e10000000486b576d1000000036507fb5100000002096be301000000015b9d420100000003e9a63c31000000015b8dade1000000015b9c53e1000000000000000,0x10000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,39],⟨[],[0]⟩⟩,[(20051,.height 7),(30076,.height 8),(13120,.vote 4 5),(6677,.vote 5 6),(20051,.gap 4 6),(10025,.successor 6)],0x10000002a9369060100000024f943e9010000002736edd201000000219cc8b501000000219cc8b50100000020dd18710100000019c4f9af0100000016687e7b0100000016687e7b01000000142ad4920100000018a62864010000000ef05ba50100000018a64d03010000000ef06cbc01000000142af931010000000b34518d010000000ef05ba50100000006b8ef15010000000b34518d01000000047b53d2010000000fafa55f0100000006b8fdbb010000000b34518d01000000047b53d201000000047b53d201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,23,47],⟨[],[0]⟩⟩,[(18259,.height 7),(18259,.height 8),(28460,.vote 4 5),(35023,.vote 5 6)],0x10000002657a60c31000000220487ca0100000022b0b379010000001e9be9a7010000001e9be9a7010000001a871fd5010000001a871fd50100000016725603010000001672560301000000125d8c310100000010532748010000000d9aa0bc01000000125d8c31010000000d9aa0bc010000000d9aa0bc010000000a33f88d01000000082993a401000000061f2ebb01000000061f2ebb010000000414c9d201000000061f2ebb010000000414c9d201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,23,55],⟨[],[0]⟩⟩,[(31045,.height 7),(31045,.height 8),(6494,.vote 4 5),(3033,.vote 5 6),(28383,.wait 4 5 4)],0x100000033f98d22210000002d554fd84100000030352fb1210000002990f267410000002990f2674100000025cc94f6410000001edc2774010000001b17ca03010000001b17ca030100000017536c9201000000262a460a5100000017215d2401000000206a80634100000011f157ff010000001f39de7d61000000115905db010000001721644a610000000a689d1d0100000011590bd05100000006f068be0100000011590bd05100000006f068be0100000006f06d8241000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,23,63],⟨[],[0]⟩⟩,[(18619,.height 7),(18619,.height 8),(60888,.vote 4 5),(1875,.vote 5 6)],0x1000000275f0484010000002335a142010000002335a142010000001f0c3e00010000001f0c3e00010000001ae2dabe010000001ae2dabe0100000016b9777c0100000016b9777c010000001290143a0100000010a58d08010000000ddf4adc0100000016e3a1eb010000000e90db67010000000ddf4adc010000000a677825010000000852c68401000000063e14e301000000063e14e30100000004296342010000000429634201000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,23,87],⟨[],[0]⟩⟩,[(33236,.height 8),(42371,.vote 4 5),(24216,.vote 6 7),(89,.wait 4 5 4),(89,.wait 6 7 6)],0x10000002514ddbc51000000215df404e1000000215ead01410000001da8066a210000001da8066a2100000019f224ba610000001d17849a7100000019632cb97100000019632cb97100000015af11fd5100000012a1543ee1000000128dd53fc10000001637fdb4c10000000eced3a9010000000b2d807d610000000b1f937e010000000786d876e10000000778eb77810000000778eb7781000000076dc77801000000000decff61000000000591ffc1000000000591ffc1000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,23,95],⟨[],[0]⟩⟩,[(63319,.height 8),(6440,.vote 6 7),(30241,.wait 6 7 6)],0x10000003ab075c2e1000000339ce38de1000000339ce38de10000002c895158e10000002c895158e100000025c6e70fc10000002eca1e7ae100000027b68c45e100000027b68c45e100000020f421fcc100000022a4bbd6410000001d41c37ac100000016fd72ce01000000122aadbb0100000013db4794810000000e784f390100000025098049a10000001aeed291b1000000153ab69f010000000e27246a010000000764b73dc1000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,23,119],⟨[],[0]⟩⟩,[(29711,.height 4),(57173,.height 8),(13116,.wait 4 5 4)],0x100000043a48cb9810000003a11fa26010000003eb8119e8100000035257f0b0100000035257f0b01000000303903f0010000002660099d0100000021738e820100000021738e82010000001c871367010000002f9570f881000000198eee3c010000002a525ddd0100000016a06d54010000002633273381000000132b32ad010000002633273381000000132b32ad010000001c488dcd410000000cc7771e0100000009d8fa5301000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,23,127],⟨[],[0]⟩⟩,[(76000,.height 8),(24000,.vote 4 5)],0x1000000503ac763c100000047868c0001000000483da700010000003fbf4660010000003fbf46600100000038538e40010000003b74a4600100000032f643c00100000032f643c0010000002a77e320010000002a77e3200100000021f98280010000002fd52da00100000021f982800100000021f9828001000000197b21e00100000021f9828001000000197b21e001000000197b21e00100000010fcc14001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,7,31,0],⟨[],[0]⟩⟩,[(47806,.height 8),(6298,.wait 6 7 6),(45896,.nested 7 8)],0x100000030efe1f9910000002a4f199d610000002a51eabf8100000023b1e70f8100000023b1e70f810000001d286c708100000023a6a287010000001d069ed7010000001d069ed701000000167781f3c1000000167781f3c10000000fc6977701000000181c998c010000001230c5ca010000001230c5ca010000000c44f208010000000264c27d81000000006d4a84010000002e96c82391000000282ca50961000000282f762b8100000021c617bd8100000021c617bd810000001b7342608100000021bad335010000001b5174c7010000001b5174c70100000014f8fd25c100000014f8fd25c10000000e7eb7eb0100000016d4ba0001000000111f8b8001000000111f8b80010000000b6a5d0001000000018a2d7581000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,0],⟨[0],[]⟩⟩,[(47504,.height 7),(5119,.wait 5 6 5),(47377,.nested 6 7)],0x1000000293d111b11000000293f5b3dc1000000229d63ad01000000229d63ad010000001c0dbd31c100000022943b22410000001bf24391810000001bf2439181000000155e08d0e1000000155e08d0e10000000eae54700100000018454fe9010000001235cd05410000001235cd05410000000c264a2181000000014eebae410000000007445a010000002fb7b097b10000002918bb5911000000291b057bc1000000227cb01801000000227cb018010000001bf0abc9c10000002273878d410000001bd53229810000001bd532298100000015449995e100000015449995e10000000e98876201000000182f82db010000001223a224410000001223a224410000000c17c16d81000000014062fa41000000000000000,0x2,4⟩,
  ⟨⟨[0,0,1,1,7,7,31,1],⟨[],[0]⟩⟩,[(47424,.height 8),(7679,.wait 6 7 6),(44896,.nested 7 8)],0x10000002e3e14fd710000002a89089291000000280a39c54100000023fe890d4100000023fe890d410000001d8c145ac100000023f0cc02810000001d62dd3a810000001d62dd3a8100000016e98a02a100000016e98a02a10000001046ffaa81000000175997ac0100000011a75b910100000011a75b91010000000bf51f76010000000301eafa410000000090a7400100000027b5c452910000002173986d410000002173986d410000001b49775ac10000002165db62810000001b20403a810000001b20403a8100000014ef40a2a100000014ef40a2a10000000e9509ea8100000015a7a1ec01000000103db97101000000103db971010000000ad3d0f60100000001e09c7a41000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,7,31,2],⟨[],[0]⟩⟩,[(47354,.height 8),(7731,.wait 6 7 6),(44915,.nested 7 8)],0x10000002ccbaaea7100000026dba2f6510000002a7ab569c100000023eea4898100000021010af4410000001d7e3d60c100000020bdab20210000001d54becd810000001ad23b290100000016dd6d36e100000016dd6d36e1000000103c9d0d01000000174714e7010000001198338fc10000001198338fc10000000be952388100000002fafcb941000000008b8f8a0100000027c0e7b7c1000000217a9e9c810000001b4fff38c10000001b2680a58100000014f4f6d3e100000014f4f6d3e10000000e99ee6f0100000015a4664901000000103b4cb6c1000000103b4cb6c10000000ad233248100000001e3dda541000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,7,31,3],⟨[],[0]⟩⟩,[(47290,.height 8),(7750,.wait 6 7 6),(44961,.nested 7 8)],0x10000002c5d1263a100000026c668147100000027e342c38100000023dbde824100000020ed8064810000001d6d09468100000020aa09d2e10000001d437098010000001ac0447e8100000016cdac948100000016cdac9481000000102e4fe28100000017389ad901000000118bc53041000000118bc530410000000bdeef878100000002ef967e81000000008544360100000021842b8f410000001b57f86e810000001b2e5fc00100000014fb3dd78100000014fb3dd7810000000e9e83408100000015a8ce3701000000103e9aa941000000103e9aa9410000000ad4671b8100000001e50e1281000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,31,5],⟨[],[0]⟩⟩,[(47718,.height 8),(9072,.wait 6 7 6),(43210,.nested 7 8)],0x10000002d39e67cf1000000280a341a7100000027809b9701000000222b62850100000024fc878e810000001e92b4b50100000021e7a4d3c10000001bf7e3d2010000001e6203910100000017f013318100000017f0133181000000114d71ae01000000171ce1ae010000001196260c810000001196260c810000000c0f6a6b0100000004082ea7010000000101f3280100000020a744c7810000001abe6b82010000001a8dba5e01000000149cc39281000000149cc392810000000e7b1ba30100000014170836010000000f114628810000000f114628810000000a0b841b010000000237cbc401000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,7,31,7],⟨[],[0]⟩⟩,[(47593,.height 8),(9140,.wait 6 7 6),(43267,.nested 7 8)],0x10000002c8e303141000000272d5c2021000000276506b6c10000002213612bc10000002213612bc10000001e7f1055c10000002134b6d1410000001be31146410000001be311464100000017df6b430100000017df6b4301000000113fc6304100000016fe02d901000000117c646bc1000000117c646bc10000000bfac5fe8100000004007c0ac100000000f78924010000001acb8f4e0100000014a7aecd4100000014a7aecd410000000e83ce4c810000001417676d010000000f118d91c10000000f118d91c10000000a0bb3b681000000023c0d4b01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,31,9],⟨[],[0]⟩⟩,[(3385,.height 6),(35419,.height 8),(29687,.vote 7 8),(5602,.wait 6 7 6),(20593,.nested 7 8),(5313,.slope 6 7)],0x100000024796ea8c1000000203c9b37910000001fe2aca8810000001b8c7bac810000001b8c7bac8100000016df2df1410000001dc37530c100000018d9f94c0100000018d9f94c0100000013ff860b0100000012a7d741410000000f15b790c10000000f218cb9210000000d416c6e410000000c1ad69cc100000009f110dd810000000848d69661000000035059bc0100000010820e40c10000000d40bf3a010000000d40bf3a010000000a0e78d70100000006ccd73ac100000004f88c184100000003505d6581000000035051ef81000000000000000,0x80,3⟩,
  ⟨⟨[0,0,1,1,7,7,31,11],⟨[],[0]⟩⟩,[(30415,.height 8),(16514,.vote 3 4),(23239,.vote 7 8),(6215,.wait 6 7 6),(18537,.nested 7 8),(5079,.slope 6 7)],0x10000001d0a596c4100000019a42b4f4100000019a42b4f41000000163dfd324100000015921ab551000000120b691d91000000163841acf10000001398f4f411000000128fc86e910000000fbede5b710000000ea8d1ee610000000bc36c34910000000bfac514210000000a9e98154100000009956b8fc100000007f6f36f8100000006a3166fd100000002a7aa24010000000a4e253e8100000007c7e3b7e1000000052046a30100000003fb6ebb4100000002a79f278100000002a79b0241000000000000000,0x400,3⟩,
  ⟨⟨[0,0,1,1,7,7,31,13],⟨[],[0]⟩⟩,[(30910,.height 8),(14396,.vote 2 3),(24454,.vote 7 8),(7148,.wait 6 7 6),(18815,.nested 7 8),(4276,.slope 6 7)],0x10000001ee5125e410000001c2f8bf7e1000000198b0358110000001616abbe11000000163b5f8cc10000001281359b91000000194f3d59a1000000132dccec01000000143af382810000001053375fc10000000f193505810000000c52824de10000000c33f0b2e10000000ad04de9c100000009c3275341000000081c3ae48100000006c22aa6c100000002b414da010000000ac4aa87810000000836f8d1c100000005904e2ce1000000040e19c8c100000002b411308100000002b40d4501000000000000000,0x400,3⟩,
  ⟨⟨[0,0,1,1,7,7,31,15],⟨[],[0]⟩⟩,[(24888,.height 8),(30242,.vote 2 3),(20529,.vote 7 8),(5838,.wait 6 7 6),(15147,.nested 7 8),(3355,.slope 6 7)],0x10000001a2566f0c1000000175d59c8c100000014954ca0c100000011cd3f78c100000011cd3f78c10000000eea85a991000000150635c4810000000f761b74810000000f761b74810000000d2a100f010000000c2d4517c100000009f2e8714100000009d40b5c6100000008b58439c100000007dcd64141000000068823a08100000005716ed4a1000000022d626e0100000006a1e8c5010000000481725e4100000003440e26c1000000022d5ec481000000022d5ca281000000000000000,0x2000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,23],⟨[],[0]⟩⟩,[(15954,.height 8),(35740,.vote 2 3),(28031,.vote 4 5),(4708,.vote 7 8),(4112,.wait 6 7 6),(9699,.nested 7 8),(1757,.slope 6 7)],0x100000010c44a41010000000efbd7ab010000000dcdde96410000000c056c00410000000c056c00410000000a2ddceec10000000d3365150100000009a27fe90100000009a27fe90100000007e51651010000000886f4ea41000000067fdc48a1000000074df51b41000000050ce39d410000000597a269c10000000431ba4481000000037ec38d010000000165e9fa01000000045536fc4100000003011357a10000000218d978c10000000165e650810000000165e5aa01000000000000000,0x10000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [0,0,1,1,7,7,23,31,39,159,0,0,0] [0,0,1,1,7,7,31,23,0,0,0,0,0] 12 .minima := by
  have v := (Vetted.join (Vetted.all validated1) (Vetted.join (Vetted.all validated2) (Vetted.all validated3)))
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .split [.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [0,0,1,1,7,7,23,31,39,159,0,0,0] [0,0,1,1,7,7,31,23,0,0,0,0,0] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [0,0,1,1,7,7,23,31,39,159,0,0,0] [0,0,1,1,7,7,31,23,0,0,0,0,0] 10 .one := by
  have v := Vetted.nil
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .split [.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,7,7,23,31,39,159],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,39,191],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,39,223],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,39,255],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,39,295],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,39,303],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,39,311],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,39,319],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,39,375],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,39,383],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,39,447],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,39,511],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,7,7,23,31,47],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[7]⟩,⟨[0,1,2,3,5,7],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,55],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[7]⟩,⟨[0,1,2,3,5,7],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,87],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[7]⟩,⟨[0,1,2,3,5,7],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,95],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[7]⟩,⟨[0,1,2,3,5,7],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,119],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[7]⟩,⟨[0,1,2,3,5,7],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,127],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[7]⟩,⟨[0,1,2,3,5,7],[9]⟩,⟨[0,1,2,3,5,7,9],[11]⟩,⟨[0,1,2,3,5,7,9,11],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,159],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,191],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,223],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,255],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,7,7,23,39],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,47],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,55],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[7]⟩,⟨[0,1,2,3,5,7],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,87],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,95],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,119],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[7]⟩,⟨[0,1,2,3,5,7],[]⟩],.split [.leaf ⟨[0,0,1,1,7,7,23,127,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,127,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,127,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,127,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,127,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,127,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,127,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,127,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,127,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,127,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,127,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,127,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,127,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,127,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,127,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,127,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,127,119],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,127,127],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,127,255],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩]]],.split [.split [.leaf ⟨[0,0,1,1,7,7,31,2,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2,127],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2,130],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2,131],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2,135],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2,139],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2,143],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2,151],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2,159],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2,167],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2,175],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2,183],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2,191],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2,223],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2,255],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,7,31,3,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,3,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,3,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,3,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,3,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,3,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,3,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,3,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,3,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,3,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,3,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,3,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,3,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,3,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,3,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,3,127],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,3,131],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,3,135],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,3,139],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,3,143],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,3,151],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,3,159],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,3,167],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,3,175],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,3,183],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,3,191],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,3,223],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,3,255],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,7,7,31,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,7],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,9],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,11],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.split [.leaf ⟨[0,0,1,1,7,7,31,13,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,13,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,13,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,13,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,13,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,13,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,13,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,13,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,13,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,13,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,13,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,13,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,13,55],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,13,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,13,95],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,13,127],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,13,141],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,13,143],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,13,159],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,13,175],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,13,191],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,13,223],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,13,255],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,7,31,15,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,15,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,15,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,15,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,15,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,15,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,15,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,15,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,15,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,15,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,15,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,15,47],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,15,55],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,15,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,15,95],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,15,127],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,15,143],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,15,159],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,15,175],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,15,191],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,15,223],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,15,255],false⟩ [⟨[0,1],[]⟩]],.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,7,7,23,31,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,87],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,119],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,127],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,159],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,191],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,223],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,23,31,255],true⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,1,7,7,23,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,23,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,23,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,23,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,23,87],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,23,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,23,119],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,23,127],true⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,1,7,7,31,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,7,31,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,31,15],true⟩ [⟨[0],[1]⟩],.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [0,0,1,1,7,7,23,31,39,159,0,0,0] [0,0,1,1,7,7,31,23,0,0,0,0,0] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,0,1,1,7,7,23,31,39,159],⟨[0,1],[]⟩⟩,[(2663,.height 8),(4961,.height 9),(32742,.vote 1 2),(25150,.vote 3 4),(5002,.vote 5 6),(22535,.vote 6 7),(4301,.vote 7 8),(167,.wait 3 4 3),(2480,.both 6 7)],0x10000000945d1fc11000000086c24df31000000086c24df31000000078dd5de610000000907c40301000000075d129d01000000075d129d010000000687b9ea010000000699f52c210000000601843f8100000006a92d7fd1000000053285ac010000000504d05781000000046c623c010000000387df2e4100000002ef76b501000000033baec94100000002a3465001000000048a2d30010000000372e0e5010000000298d0df0100000002214f9c0100000003edc6e04100000002d102840100000002a34d2f8100000002570f790100000001728c6b4100000001265457010000000221426d01000000011bdee601000000026168ca01000000017ce4ca0100000000e4912f01000000009860ca010000000098563e01000000000000000,0xc001ad230000000000000c0900000000000380d6d518000000004000000000604800000000000b81a6c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,0,1,1,7,7,23,31,39,191],⟨[0,1],[]⟩⟩,[(30,.height 8),(5751,.height 9),(42876,.vote 1 2),(23051,.vote 3 4),(3329,.vote 5 6),(22932,.vote 6 7),(2003,.vote 8 9),(28,.both 6 7)],0x100000007ba048c8100000007149f3d8100000007149f3d81000000066f279f0100000007460b750100000005fb40d70100000005fb40d7010000000555db88010000000583b8a00100000004e0477cc100000005c99db1010000000480c31ac1000000047f4f5fa100000003dbcf29a100000003deadf121000000033b2a9b810000000338ce6ef10000000295740bc1000000029e011a8100000001f7bfa4c10000000298d8320100000001f372e3010000000522eecb0100000003d9dba10100000003d8ff7a410000000335703181000000028fce2ac100000001ec20bc81000000014c83c5010000000149132a0100000000044bb1e10000000001b774010000000001b84d81000000000000000,0x102691800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,0,1,1,7,7,23,31,39,223],⟨[0,1],[]⟩⟩,[(454,.height 8),(4862,.height 9),(41459,.vote 1 2),(20603,.vote 3 4),(5081,.vote 5 6),(27153,.vote 6 7),(388,.vote 8 9)],0x100000006c44acc01000000062c334001000000062c33400100000005941bb40100000006a211cf810000000571e2b7810000000571e2b78100000004d9cb2b8100000004fc0428010000000463ec9c0100000004fc04280100000003cbd5100100000003cbd510010000000333bd840100000002a8a32a0100000002108b9e01000000029ba5f80100000002038e6c010000000333bd840100000002038e6c010000000178741201000000016b76e0010000000458d2d00100000003429e1c0100000003429e1c0100000002b783c201000000022c69680100000001a14f0e0100000001a14f0e01000000011634b4010000000026f796010000000019fa6401000000000000000,0x4004d28000000000000000000000000000604d2300000000000000000000000152000000000000000040510000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008009a460000000000000006200000000000204d21800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002,8⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,39,255],⟨[0,1],[2]⟩⟩,[(20519,.vote 3 4),(46228,.vote 6 7),(6658,.late 2 9),(19949,.late 2 10),(6646,.slope 8 9)],0x10000001a63d91201000000176a9d9501000000159e81f7010000001451a9fa0100000015ca8acdb100000014d08a720100000013378e576100000011d74ef501000000115875d0010000000fdbdbbb010000001118fe41010000000ede1378010000000e1fca17010000000ca33002010000000e20b477010000000b2778fa010000000b2778fa01000000082e3d7d010000000b2778fa01000000082e3d7d01000000082e3d7d0100000005350200010000000be4d0a80100000008eb9c7e0100000008eb9c7e01000000076f02690100000005f26854010000000475ce3f010000000475ce3f0100000002f9342a0100000002f942d001000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,0,1,1,7,7,23,31,39,255],⟨[0,1,2],[]⟩⟩,[(4,.height 8),(5116,.height 9),(50992,.vote 1 2),(17131,.vote 3 4),(4046,.vote 5 6),(21255,.vote 6 7),(1456,.vote 8 9)],0x100000006360ac80100000006360ac80100000005a38ec8010000000684c97901000000055fd17901000000055fd1790100000004cd557901000000050722d6010000000474c42201000000051112c80100000003ec1ac80100000003ec1ac80100000003599ec80100000003599ec80100000002c722c80100000002c722c8010000000234a6c80100000003599ec8010000000234a6c8010000000234a6c80100000001a22ac8010000000492f5a001000000036e383801000000036e38380100000002dbd9840100000002497ad00100000001b71c1c0100000001b71c1c010000000124bd680100000000003a9801000000000000000,0x88000000000000000000044000000000000000000000000000000000000000000004400000000000000000000000110000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,39,295],⟨[0,1],[]⟩⟩,[(22472,.height 9),(11837,.vote 6 7),(16998,.vote 7 8),(1905,.wait 3 4 3),(6600,.successor 5),(9900,.both 6 7),(18444,.both 7 8),(11844,.successor 8)],0x10000001a076bc3e100000017899aadc100000017899aadc100000015ee1a6e41000000169b179e21000000144eaa6921000000144eaa692100000012bf110c2100000012be41c961000000103cbc876100000014bdf88cc1000000118ef1d8e1000000118e2296210000000f0ca002610000000be0a57d0100000009808134c10000000ab088f8010000000850675e01000000098086914100000007eb135e0100000004c04481c100000003903007810000000f8bc200c10000000dd090a7810000000d10acb9410000000be09156e100000007eb15016100000005f04bdfc100000005f052936100000002602398010000000a19e3a3a100000008729366410000000850691881000000072050ad8100000003902b97410000000260191b0100000002601e7781000000000000000,0x6980000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,39,303],⟨[0,1],[]⟩⟩,[(22451,.height 9),(13356,.vote 6 7),(17446,.vote 7 8),(6594,.successor 5),(9891,.both 6 7),(18428,.both 7 8),(11834,.successor 8)],0x1000000198056196100000016fe02106100000016fe021061000000153855ed6100000017b10e9e31000000152eba9531000000152eba953100000013690e7231000000120e269dd1000000107a6c1ad10000001408ac2da100000012395dfcf100000010de7983510000000f4ab84ad10000000b669580f1000000097e2263210000000a36e1b0f1000000084e6b3861000000097e1bada100000007e925c01100000004bf0846c1000000038f4a668100000011994540c10000000e4c6dfbf10000000e7cf147010000000bddd3608100000007d753c14100000005eee0a37100000005eed84091000000025f82760100000008dda15a01000000071ec03da1000000025f97a661000000025f90f0e1000000000000000,0xa6000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,39,311],⟨[0,1],[]⟩⟩,[(22292,.height 9),(4516,.vote 6 7),(15027,.vote 7 8),(11750,.wait 3 4 3),(6547,.successor 5),(9821,.both 6 7),(18297,.both 7 8),(11750,.successor 8)],0x100000017396276b100000014db235df100000014db235df10000001583e2624100000010ce1f89710000000fa0839f710000000fa0839f710000000f2e375e710000001498fa60c10000000ee53f11e100000014566aec210000000e00b9d501000000136b7cd7510000000db7bb75210000000e315263b1000000096cef3f110000000d03cec6f1000000083f658f01000000096cf1be7100000007dadacdc100000004b675bb510000000388dfe4a10000001228c11ef10000000ba5631ae10000001112795c910000000b5c6ace510000000aaace48c100000005e417e4b100000005e41b03e1000000025b37d4010000000b2c14fd7100000006a5f5989100000005f208ea61000000025b41afc1000000025b442f21000000000000000,0x1a600000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,39,319],⟨[0,1],[]⟩⟩,[(22224,.height 9),(13782,.vote 6 7),(17723,.vote 7 8),(6527,.successor 5),(9791,.both 6 7),(18240,.both 7 8),(11713,.successor 8)],0x1000000193e68a36100000016c293336100000016c293336100000015017af061000000178beebf910000001510194f910000001510194f91000000134f010c9100000011df7f1d910000001067f727f100000013d4af9e6100000012223b009100000010b2b66e910000000f3b33bef10000000b492c4f310000000965ab0d610000000a1c68e6310000000838ea47610000000965bef96100000007d4c2539100000004b2e0d1010000000386255101000000117b4cae710000000ea5fcdd010000000e57482b410000000bbef2f86100000007c2fe0d4100000005df7ccb7100000005df95b271000000025971ba01000000070c1d7321000000025958826100000002596c6e61000000000000000,0x14c000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,0,1,1,7,7,23,31,39,375],⟨[0,1],[]⟩⟩,[(21376,.height 9),(7226,.vote 3 4),(14970,.vote 6 7),(23510,.vote 7 8),(8001,.wait 3 4 3),(4458,.successor 5),(12459,.both 7 8),(8001,.successor 8)],0x100000019f422733100000017a608bb1100000017a608bb1100000017a601681100000014329b985100000012b3f22b5100000012b3f22b5100000011b4d41c510000001527c50a9100000010b5bb724100000016277dbda1000000103645a80100000013a93696410000000f3727990100000010b2fb76a10000000bf54cf0d10000000f34679d610000000a76b3b2a1000000077956524100000005fab3305100000005faab18f1000000047c0710e100000012939fe5a10000000ca27299e100000010205692910000000ba359efd10000000c0224f6a100000007794a4dd1000000047bfc470100000002fd52da01000000063c5416b100000002fd4efde1000000000000000,0x2321000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,39,383],⟨[0,1],[]⟩⟩,[(20707,.height 9),(8278,.vote 3 4),(14839,.vote 6 7),(24287,.vote 7 8),(7750,.wait 3 4 3),(4319,.successor 5),(12069,.both 7 8),(7750,.successor 8)],0x10000001932cb87e100000016f729462100000016f729462100000016f7294621000000139f674ca1000000122cb365a1000000122cb365a1000000113590cba10000001487f7b611000000103e6764b1000000158445c4910000000fc2bae3f1000000131521ce610000000ecb9849f1000000102d37aea10000000b958ad1310000000eba6893e10000000a22c28361000000073d7a71c100000005cabe9ba100000005cac8cf1100000004580e1b2100000012089393a10000000c46fb19210000000fc5f4dc510000000b4fd1b2310000000bd51f6011000000073d7282a100000004581bb50100000002e567ce0100000002e55a3421000000000000000,0x2321000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,39,447],⟨[0,1],[]⟩⟩,[(21793,.height 9),(10459,.vote 6 7),(26507,.vote 7 8),(4744,.wait 3 4 3),(4135,.successor 5),(13388,.both 6 7),(11555,.both 7 8),(7420,.successor 8)],0x1000000199035da61000000172d705661000000172d705661000000157a03df6100000014ef13d90100000013074d3e0100000013074d3e010000001195d44801000000132b5b9a21000000101014daf100000013dea89a710000000ffa84d46100000011900583c10000000e74ca95e10000000bfe8608a100000009a342b5110000000a633a4f61000000080802cd210000000cd9a466f10000000ab54cf8f1000000066cd6cd7100000004d19a9fe100000010a86410f10000000cc43b1c510000000e59bbcbb10000000b3e7baf41000000072ce63a3100000004d1a98961000000080800ffe100000003366dfe0100000003365f9b81000000000000000,0x1202200400000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,39,511],⟨[0,1],[]⟩⟩,[(20589,.height 9),(15257,.vote 6 7),(64154,.vote 7 8)],0x10000001b7b2b6b01000000192e1d1401000000192e1d140100000016c14fc901000000194f9dbd0100000017028f660100000017028f660100000014b5810f01000000141cf45301000000126872b8010000001474417201000000126872b80100000011cfe5fc01000000101b646101000000101b6461010000000dce560a010000000dce560a010000000b8147b3010000000b8147b3010000000934395c010000000934395c0100000006e72b05010000000fda24c4010000000dce560a010000000d35c94e010000000b8147b3010000000934395c0100000006e72b050100000006e72b0501000000049a1cae01000000000000000,0x182000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,47],⟨[0,1],[2]⟩⟩,[(47919,.vote 1 2),(11499,.vote 3 4),(3735,.vote 5 6),(12081,.vote 6 7),(9701,.vote 7 8),(2164,.both 6 7),(4032,.both 7 8),(8868,.late 2 9)],0x10000000ae909990100000009eb526d01000000092a29dd4100000008ed9b410100000009b279f6c1000000083f5bb84100000007b70b9ec10000000741a48c41000000070072ad6100000006817ae86100000007efe4150100000005f475bd01000000057f1fe6c100000004ffd8758100000003f3fe7e410000000341386c81000000037a97aa4100000002d04c248100000002f3df17410000000215408fa100000001a78e50010000000125acf00100000001f0987501000000018ed1a5810000000084f244810000000084ed1c81000000000000000,0x60000005200000000000000005900000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,47],⟨[0,1,2],[3]⟩⟩,[(52791,.vote 1 2),(11965,.vote 3 4),(3628,.vote 5 6),(10127,.vote 6 7),(6738,.vote 7 8),(2400,.both 6 7),(4472,.both 7 8),(7879,.late 3 9)],0x10000000898a0be0100000007efd316c100000007b73539010000000868ef6a61000000071f34b40100000006a6186061000000063dc92f0100000005ee1eed01000000059946444100000006d5c9b4010000000512f2aa010000000490d01301000000043b9f210100000003128bd70100000002843dd98100000002c3e10d01000000023efa7901000000029e62d68100000001c379db41000000012dd4408100000000d5c20d010000000226cb7c8100000001ba58fa010000000093765f0100000000936c3c01000000000000000,0xc000800240000074000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,0,1,1,7,7,23,31,47],⟨[0,1,2,3],[5]⟩⟩,[(69181,.vote 1 2),(4111,.vote 2 3),(2985,.vote 5 6),(6248,.vote 6 7),(9628,.vote 7 8),(892,.both 6 7),(1662,.both 7 8),(5293,.late 5 9)],0x1000000059dede84100000005067ed14100000005c179774100000004e3f78d21000000053553d101000000049de4ba010000000497b27aa10000000434823ab100000004218a9b0100000003bc5953c1000000038bfbb4c10000000328aa9e4100000002ba41f9810000000241b6fba100000002595d254100000001e450dbc100000001c420632100000001445775c1000000013b256b6100000000d6c1e2c100000000ccb2ba2100000000a464f6010000000036cd16410000000036cac981000000000000000,0x82000000100080080404000890402000224000800400003e0000,10⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,47],⟨[0,1,2,3,5],[7]⟩⟩,[(63376,.vote 1 2),(20432,.vote 2 3),(9060,.vote 3 4),(1286,.vote 6 7),(1776,.vote 7 8),(658,.both 6 7),(1227,.both 7 8),(2184,.late 7 9)],0x100000001f1bcd34100000001ed1495410000000191ae90410000000191ae90410000000174c4a341000000015b6604c1000000013ba1847100000001e5d6bbe10000000168de8be100000001452dcda1000000012d26e52100000000dba9638100000000b3f7621100000000c5712c6100000000a053b2e100000000a4761021000000007d6c69e10000000054b85cf1000000003beb9de1000000009725e3510000000079640b8100000000287c772100000000286b1d41000000000000000,0x1000800100818900224206240200989081000c0000fc0000000,12⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,47],⟨[0,1,2,3,5,7],[]⟩⟩,[(183,.height 6),(183,.height 7),(321,.height 8),(52691,.vote 1 2),(24764,.vote 2 3),(13347,.vote 3 4),(5484,.vote 4 5),(1702,.vote 5 6),(840,.vote 6 7),(485,.vote 7 8)],0x100000000e01a9b0100000000b8cb210100000000b8cb210100000000a5236401000000008c3f5201000000007dd3ea01000000008e7a9c01000000006a2c2d010000000064efd80100000000568470010000000046cf71010000000038640901000000003da05e01000000002f34f6010000000035bae20100000000240c8401000000001b8d390100000000125e26010000000029e2a801000000001f69fe01000000000a78aa01000000000a78aa01000000000000000,0x220000e00600f00f951e0c03e0a8fe2aa8ff1551fcd478e150ff0aaa3fe15547fcdb6a7e185547fc55aa3ff07e0001ff00fc0a000000020400c080608e164038389c01c8c4e72bacc30f23ce33c01cc738cf25ce6732bacc5e479c67803cc79c6792f38cf173317c1e719c03c8f38cf179cc8f078980f0789c0707f00,24⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,55],⟨[0,1],[2]⟩⟩,[(51304,.vote 1 2),(9495,.vote 3 4),(4607,.vote 5 6),(9820,.vote 6 7),(5742,.vote 7 8),(611,.wait 3 4 3),(3176,.both 6 7),(5917,.both 7 8),(9327,.late 2 9)],0x10000000ac6f530c100000009bdbff7610000000907e4313100000008bad2a511000000097104c291000000080da74531000000077e48fa910000000714496131000000074f25d321000000068433319100000007b7e552c1000000059eebd18100000005acd2018100000004dd4718a1000000037a6e9fe100000002b754aab1000000034aa43c21000000027b18fa610000000318d955110000000206ded9a10000000131200e9100000000dc01c52100000002aacbcf91000000024941c94100000001249fcf5100000000c315702100000000c316e901000000000000000,0x400148000000000e800000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,55],⟨[0,1,2],[3]⟩⟩,[(64462,.vote 1 2),(12068,.vote 3 4),(7284,.vote 6 7),(2600,.vote 7 8),(220,.wait 3 4 3),(3281,.both 6 7),(6562,.late 3 8),(3522,.late 3 9)],0x100000009807ee441000000084a7ca141000000086648cc4100000008d7b8d1c1000000073e4dc34100000006a34ca1c1000000062417ab4100000005e7732f71000000051df96ce1000000080184e64100000005bf53c54100000005338a64d100000004b93586e1000000038adee0d100000002c15d89a100000003261afad1000000025c99a3a1000000029fc8077100000001f7d64d81000000012e4bb20100000000c987cc0100000002c153ff71000000025c9e22e1000000012e477cd100000000c98a0ba100000000c98a0ba1000000000000000,0x13000c8001500000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,0,1,1,7,7,23,31,55],⟨[0,1,2,3],[]⟩⟩,[(174,.height 6),(174,.height 7),(1231,.height 8),(59204,.vote 1 2),(20164,.vote 2 3),(12172,.vote 3 4),(66,.vote 5 6),(3393,.vote 6 7),(3421,.vote 7 8)],0x100000001cec53d0100000001a1984c0100000001cec53d0100000001746b5b0100000001746b5b0100000001473e6a010000000142440001000000011a1179010000000178b5fd01000000011e5c1b01000000011961b10100000000f12f2a0100000000e23fec0100000000ba0d650100000000bf07cf010000000096d5480100000000828c6901000000005a59e2010000000069a857010000000046703a010000000022d8e601000000001dde7c01000000000eef3e010000000009f4d4010000000009f4d401000000000000000,0x12420108000480001640164005a6002c800b66001520012860000780a44080000000000000000002,10⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,63],⟨[0,1],[2]⟩⟩,[(48804,.vote 1 2),(11391,.vote 3 4),(3488,.vote 5 6),(11861,.vote 6 7),(8241,.vote 7 8),(2483,.both 6 7),(4626,.both 7 8),(9105,.late 2 9)],0x10000000b01e19cc100000009fd6299c1000000093a0cd35100000008f8e396c100000009c60188b10000000848f8381100000007bd0382b1000000074479351100000006f1813a81000000067e6fadb100000007f46493c100000005eb668dc100000005783a95d10000000504cd84e100000003d17bc2b10000000322f9c5c10000000364cb36f100000002c0038aa100000003077762d10000000217557fa1000000018a29d7a10000000113befb4100000001c990932100000000988594210000000098856ae1000000000000000,0x600028800000000001d000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,63],⟨[0,1,2],[3]⟩⟩,[(56015,.vote 1 2),(12165,.vote 3 4),(2659,.vote 5 6),(8572,.vote 6 7),(4403,.vote 7 8),(2791,.both 6 7),(5199,.both 7 8),(8195,.late 3 9)],0x100000008b8d0d34100000007e0a0c84100000007ce5ada41000000085e9896610000000707a472810000000689aca461000000061d2e798100000005b1988b710000000549643d1100000006e3e4e141000000050ef8ef41000000048d8572d100000004461d7a0100000002ecb659110000000262e786f100000002acdc8b71000000022dfc808100000002961ae85100000001c7ec4731000000010c14db3100000000c14c4661000000020238a6e100000000ab63f3c100000000ab70bf61000000000000000,0x90003200022000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,63],⟨[0,1,2,3],[5]⟩⟩,[(59902,.vote 1 2),(20415,.vote 2 3),(10555,.vote 3 4),(192,.vote 5 6),(2032,.vote 6 7),(1629,.vote 7 8),(909,.both 6 7),(1694,.both 7 8),(2671,.late 5 9)],0x100000002a98f9ac1000000025d249dc1000000025772858100000001e7ab16210000000210b9a0c100000001c44ea3c100000001a143b871000000017f464441000000023ef5d44100000001a61fda41000000017bf512310000000164a7692100000000f4204f5100000000c7304f4100000000df4c691100000000b5ec576100000000c47d1f31000000009494dfd100000000576b3761000000003f0762c100000000a79140e10000000037dd91e10000000037d61d21000000000000000,0x880002008011408a011204480624080780000,11⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,63],⟨[0,1,2,3,5],[7]⟩⟩,[(59439,.vote 1 2),(21484,.vote 2 3),(11329,.vote 3 4),(1788,.vote 6 7),(1437,.vote 7 8),(780,.both 6 7),(1453,.both 7 8),(2290,.late 7 9)],0x100000001f89cec4100000001f3bad0c10000000193e52d810000000193e52d810000000175940041000000015782d361000000013a65875100000001ece353810000000169da67810000000145acd7810000000131ba202100000000d1321be100000000aab0a13100000000bf5c2001000000009be8d6e100000000a3bf5101000000007f6561c1000000004ae54e910000000036012121000000008fb6bcc1000000002fe694a1000000002fe99381000000000000000,0x220000200801240890089118900c620401e000000,11⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,63],⟨[0,1,2,3,5,7],[]⟩⟩,[(254,.height 6),(254,.height 7),(604,.height 8),(57331,.vote 1 2),(24060,.vote 2 3),(13444,.vote 3 4),(1831,.vote 4 5),(1172,.vote 6 7),(1050,.vote 7 8)],0x10000000123d3080100000000e431f80100000000e431f80100000000c461700100000000bd1d160100000000a490e80100000000f2baac0100000000b3199c0100000000abd542010000000093491401000000007d7c06010000000064efd801000000006c3432010000000053a80401000000005529c201000000003d5e73010000000033d77c0100000000228fa801000000002b9a1c01000000000e88b401000000000e88b401000000000000000,0x1481104110600600012404011202240948811204a4c0101e0,12⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,87],⟨[0,1],[2]⟩⟩,[(56511,.vote 1 2),(13665,.vote 3 4),(6547,.vote 5 6),(5520,.both 5 6),(2557,.successor 6),(5135,.late 2 8),(9273,.late 2 9),(790,.slope 7 8)],0x10000000cd5f578010000000b39be20010000000a375c69d10000000990bf58810000000c29432e0100000009ce4cd10100000008f0d47e01000000083db10e01000000090ced66010000000748dad50100000006ea9e840100000004ee0b34010000000584b32c01000000044485280100000006d7c8c98100000005bd486d01000000041ed98101000000031724f58100000004a2c2f00100000001fc9ddc01000000034fb37981000000015316a401000000046a2a7601000000034fa12a0100000001fc8bfd01000000015307fe010000000153128a01000000000000000,0x1080020800000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,87],⟨[0,1,2],[3]⟩⟩,[(58534,.vote 1 2),(14944,.vote 3 4),(5295,.vote 5 6),(5011,.both 5 6),(2321,.successor 6),(4563,.late 3 8),(8516,.late 3 9),(816,.slope 7 8)],0x10000000a2bed2581000000094160be4100000008aa21e9d10000000b055aab1100000008e20262b10000000818f7c11100000007765a8021000000083721aef1000000069cc3064100000006428c09410000000474e4714100000004f447cfe100000003db01bab10000000628218911000000052eb6205100000003b4249c0100000002c71b750100000004353311a100000001cda4c9e100000003017e83110000000133c9f2010000000401fd435100000003017e831100000001cdaeeb010000000133c9f2010000000133ce76e1000000000000000,0x21000208000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,0,1,1,7,7,23,31,87],⟨[0,1,2,3],[5]⟩⟩,[(67985,.vote 1 2),(6327,.vote 3 4),(10784,.vote 5 6),(1950,.vote 7 8),(2486,.both 5 6),(2668,.late 5 8),(7800,.late 5 9)],0x10000000931a59d010000000800665c3100000008bae9b9a10000000704d6132100000007a5be44a1000000067f7aa281000000068bad4ee1000000056f2f1f11000000065d26b48100000004946ae081000000048b0c0dc100000003b5474061000000055e24c7b100000004bb37fea100000003e359920100000003406a250100000003ecea3f410000000219af47c100000002ecc801b100000001be51d00100000001fcf147a1000000017db647b100000000e4ff0c010000000098aa08010000000098b497c1000000000000000,0x80420221000884000082000c0000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,87],⟨[0,1,2,3,5],[7]⟩⟩,[(68797,.vote 1 2),(4933,.vote 3 4),(11032,.vote 5 6),(3066,.vote 7 8),(116,.both 3 4),(1700,.both 5 6),(1700,.both 7 8),(8656,.late 7 9)],0x100000006faa7728100000007799485010000000615f8bb010000000615f8bb0100000005aa83608100000005c25798c100000004d1665dc100000005b2677c010000000423672b01000000043edb92410000000369b08d0100000004bd5e88c10000000405a3a58100000003a15842c1000000030093fb41000000039ad01cc100000001fe7cefc10000000266062f8100000001952cda81000000015c0da40100000001050faa41000000009c9cc9c100000000686caa8100000000686caa81000000000000000,0x402101144002286000441000340800000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,87],⟨[0,1,2,3,5,7],[]⟩⟩,[(131,.height 7),(676,.height 8),(51591,.vote 1 2),(24858,.vote 2 3),(14233,.vote 3 4),(5593,.vote 4 5),(2748,.vote 5 6),(49,.vote 6 7),(122,.both 5 6)],0x100000000e93203e100000000bb04b9e100000000bb04b9e100000000a42fc20100000000793e96c100000000757f1dc10000000080d4b7210000000059a28921000000004a0a984100000000464b1f41000000004ea782a1000000004868829100000000396bb5010000000035ac3c01000000005b42cec100000000338dc2410000000035ab44810000000026ae58010000000018fbc2610000000012bcc251000000000b3e6b0100000000077ef20100000000077e7641000000000000000,0xc2403000000000003fd0000084000084000084000084000004000000007c0,16⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,95],⟨[0,1],[2]⟩⟩,[(59267,.vote 1 2),(14338,.vote 3 4),(5552,.vote 5 6),(4972,.both 5 6),(2303,.successor 6),(4749,.late 2 8),(8230,.late 2 9),(589,.slope 7 8)],0x10000000b95f118010000000a229c0f010000000939dabed100000008a3c45c610000000afa5e72a100000008db3580c10000000813b460a10000000772550b8100000008270c81c1000000068fd0d3210000000640ebdc010000000476c1d201000000051e33688100000003de050dc100000006d84ac521000000053450f1c10000000402ebd88100000002d17a7c81000000042cf43c8100000001ca21dd8100000002fb912e610000000131715c0100000002fb912e610000000131715c010000000131692f81000000000000000,0x210004100000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,95],⟨[0,1,2],[3]⟩⟩,[(61081,.vote 1 2),(15458,.vote 3 4),(4675,.vote 5 6),(4486,.both 5 6),(2078,.successor 6),(4301,.late 3 8),(7408,.late 3 9),(514,.slope 7 8)],0x1000000092584250100000008538946d100000007cc223bb100000009e82afc8100000007fe280861000000074a2c6e8100000006b897b441000000075ae910e100000005eb862d1100000005a508ea810000000407bb4081000000049ef87841000000037df71861000000062e15e7b100000004b33536a1000000039fa4ce81000000028c19418100000003c475cd41000000019d5839c100000002b0ea1431000000011392e00100000002b0d7c4b10000000113843a0100000001138ec9c1000000000000000,0x42000410000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,95],⟨[0,1,2,3],[5]⟩⟩,[(73677,.vote 1 2),(3303,.vote 3 4),(7946,.vote 5 6),(1748,.vote 7 8),(2290,.both 5 6),(2290,.both 7 8),(8747,.late 5 9)],0x100000007aa2a2e6100000006ac4e1ad10000000741361ec100000005d32831e100000006599c270100000005642bfca1000000056f6876c10000000489636ae100000005325a8cf100000003d243924100000003f3176461000000032328a481000000055b8939210000000429ab4aa100000003c559b96100000002d4ba55a1000000033a5ae96100000001b59ed8e10000000289b63ba1000000017b1a8341000000015faa2f21000000008caa7941000000008caa7941000000000000000,0x200101010004410001080c0006000000,9⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,95],⟨[0,1,2,3,5],[7]⟩⟩,[(79606,.vote 1 2),(680,.vote 3 4),(7032,.vote 5 6),(2341,.vote 7 8),(1603,.both 5 6),(1603,.both 7 8),(7135,.late 7 9)],0x10000000569f8cb7100000006167f5b4100000004ebe765e100000004ebe765e10000000490d0aef10000000498ae37a100000003dab5d7d10000000427e67de10000000353e23e61000000037180a01100000002bc5a8d41000000046071def10000000369d1ca6100000003390be0510000000273a7763100000002d33b0c110000000189341e51000000020837b4a10000000143490ae100000000f62a543100000000627754e100000000627754e1000000000000000,0x8008100004040004410001104000e0000000,10⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,95],⟨[0,1,2,3,5,7],[]⟩⟩,[(48,.height 7),(538,.height 8),(50210,.vote 1 2),(25550,.vote 2 3),(14158,.vote 3 4),(6231,.vote 4 5),(2966,.vote 5 6),(165,.vote 6 7),(89,.vote 7 8),(45,.both 5 6)],0x100000000b02101f1000000008e9905f1000000008e9905f1000000007ded4181000000006c6021a1000000005c34d2610000000068a2eb910000000049ae1d91000000004a773f61000000003a4bf0210000000044f86e110000000032d29f81000000003caeab01000000002beaad01000000004af45161000000002bca8f210000000024501e41000000001ec8dc010000000006e371610000000002bf20010000000002c3a121000000000000000,0x6100c0058000f40fcf3974e0000000080000040180008030000201010000000404000380040000200c03c006018005c000800b808078003e0000ff00,24⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,0,1,1,7,7,23,31,119],⟨[0,1],[2]⟩⟩,[(57860,.vote 1 2),(13870,.vote 3 4),(16016,.vote 5 6),(3738,.vote 7 8),(13,.late 2 8),(8504,.late 2 9)],0x1000000099e34b50100000008aa8856010000000811cba05100000007b6dbf7010000000900936f21000000079c25960100000007193ab12100000006a87937010000000604514a0100000005b4bcf98100000006c32f980100000004dbd6da01000000041cf88c0100000003e82a7b01000000041cf88c0100000003e82a7b0100000003294c2d01000000030199d28100000004c081c80100000002d9e7780100000002d9e7780100000001e69a500100000000011da5010000000000be6e01000000000000000,0x200000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,119],⟨[0,1,2],[3]⟩⟩,[(68701,.vote 1 2),(12240,.vote 3 4),(8572,.vote 5 6),(3916,.late 3 8),(5686,.late 3 9),(885,.slope 7 8)],0x100000008c718590100000007ca1ab48100000007b4613301000000085db3234100000006cbdd4601000000063844d74100000005b926200100000005b9262001000000048f8a618100000006a1aa0d01000000047c3bc10100000004559e80010000000369849b0100000004559e80010000000369849b01000000033f516201000000026f7d098100000002aec9df01000000019c12b901000000019c12b9010000000112b72601000000019c12b9010000000112b72601000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,119],⟨[0,1,2,3],[5]⟩⟩,[(57750,.vote 1 2),(24863,.vote 2 3),(14136,.vote 3 4),(952,.vote 5 6),(1150,.late 5 8),(1150,.late 5 9)],0x100000002245cdc0100000001e28f280100000001dda79701000000017d66d18100000001a0c17401000000015ef3c001000000015ef3c0010000000117aa3d0100000001a0c17401000000011d260c01000000011d260c0100000000db585801000000011d260c0100000000db58580100000000db58580100000000a482420100000000a48242010000000062b48e010000000062b48e010000000041cdb4010000000062b48e010000000041cdb401000000000000000,0x400000000000c00000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,119],⟨[0,1,2,3,5],[7]⟩⟩,[(57817,.vote 1 2),(25405,.vote 2 3),(14416,.vote 3 4),(354,.vote 5 6),(1004,.late 7 8),(1004,.late 7 9)],0x100000001a1566101000000019d0e3701000000014905c001000000014905c001000000012e705101000000012e70510100000000f428e201000000016bd8880100000000f8f2780100000000f8f2780100000000bf7f700100000000f8f2780100000000bf7f700100000000bf7f7001000000008f9f9401000000008217390100000000562c8c0100000000562c8c01000000003973080100000000562c8c010000000039730801000000000000000,0x40000000000c00000000002,8⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,119],⟨[0,1,2,3,5,7],[]⟩⟩,[(174,.height 7),(462,.height 8),(53121,.vote 1 2),(27287,.vote 2 3),(15207,.vote 3 4),(3749,.vote 4 5)],0x100000000a20c6001000000007da7f801000000007da7f801000000006b75c4010000000057b80e0100000000503572810000000075fd1401000000005198ac01000000004585da01000000003f667801000000004585da01000000003f667801000000003353a601000000002d7d82010000000034df28010000000027a75e010000000027a75e01000000001a6f9401000000000eef3e010000000009f4d401000000000000000,0x24000020820fe000004060304107fc0000003ff38000000000000000000000003c0,19⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,127],⟨[0,1],[2]⟩⟩,[(61322,.vote 1 2),(15001,.vote 3 4),(12613,.vote 5 6),(2129,.late 2 8),(7242,.late 2 9),(1694,.slope 7 8)],0x10000000955622101000000084946e00100000007a1398901000000073d2b9f01000000087c6e24e100000006f4431201000000066437a2e100000005e827d10100000005e827d10100000004c9d1d0810000000631105e010000000418d9dc010000000418d9dc01000000030cbe9b010000000418d9dc01000000030cbe9b01000000030cbe9b010000000200a35a010000000319a5d40100000001dc304c0100000001dc304c01000000013d75880100000000dac0fa01000000000000000,0x80000000000000000000000000000000000000002,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,127],⟨[0,1,2],[3]⟩⟩,[(61938,.vote 1 2),(14096,.vote 3 4),(13102,.vote 5 6),(3349,.vote 7 8),(14,.late 3 8),(7501,.late 3 9)],0x100000007a6eed10100000007202a30b100000006cfed500100000007f13546e100000006b6b63c0100000006433244e100000005dfb4bb0100000005dfb4bb010000000508a2230100000005f8ebcf01000000044ae8cd01000000044fd879010000000373e74c01000000044fd879010000000373e74c0100000003803e7a0100000002a93cf901000000043106d3010000000283d0e5010000000283d0e50100000001ad35ee010000000000cd1401000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,127],⟨[0,1,2,3],[5]⟩⟩,[(61658,.vote 1 2),(23330,.vote 2 3),(11970,.vote 3 4),(420,.vote 5 6),(810,.late 5 8),(1477,.late 5 9),(334,.slope 7 8)],0x1000000021153d00100000001cfe5530100000001d11a78c1000000017164f96100000001948c740100000001531df7010000000159200d010000000113f79541000000018e76d601000000010b99dc01000000010cc81b0100000000ca2b5f01000000010cc81b0100000000ca2b5f0100000000cd1efc81000000008bb07f810000000094d4960100000000621abf0100000000621abf010000000041672a01000000004175d001000000000000000,0xf8000000,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,0,1,1,7,7,23,31,127],⟨[0,1,2,3,5],[7]⟩⟩,[(59391,.vote 1 2),(24681,.vote 2 3),(13619,.vote 3 4),(669,.late 7 8),(1354,.late 7 9),(285,.slope 7 8)],0x10000000196593681000000019208dc41000000013d5fb1e1000000013d5fb1e10000000122976c81000000012528d40100000000e69cdd81000000016212170100000000ee504d0100000000ef03fd0100000000b46f680100000000ef03fd0100000000b46f680100000000b630a001000000007c4fbb01000000007a565c01000000005bc0c501000000005bc0c501000000003d2b2e010000000036969c01000000000000000,0x5800000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,127],⟨[0,1,2,3,5,7],[9]⟩⟩,[(454,.height 7),(27,.height 8),(55950,.vote 1 2),(24868,.vote 2 3),(14470,.vote 3 4),(3437,.vote 4 5),(197,.vote 6 7),(598,.late 9 9)],0x1000000010fb2718100000000d1f4c78100000000d1f4c78100000000b315f281000000009bd214c10000000088bd302100000000c19674c1000000008d09f501000000008128dfb1000000006e2b2001000000007dc726b100000000688841010000000062dabf41000000004d2d14810000000047868c010000000035a4e9010000000035a4e9010000000023c346010000000019fa6401000000000000000,0x60000000004008060,8⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,127],⟨[0,1,2,3,5,7,9],[11]⟩⟩,[(441,.height 7),(56364,.vote 1 2),(24779,.vote 2 3),(14154,.vote 3 4),(3397,.vote 4 5),(260,.vote 6 7),(600,.late 11 9),(5,.slope 7 8)],0x100000000ccc36f0100000000c38a660100000000aefaec010000000096c228210000000085b5bc8100000000bc0692010000000089ae9501000000007d023501000000006be6120100000000788ba101000000006475c601000000005ea93401000000004a19ba01000000004417a401000000003311bb01000000003311bb0100000000220bd2010000000019853401000000000000000,0x3000000000000000000001e,10⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,127],⟨[0,1,2,3,5,7,9,11],[]⟩⟩,[(56,.height 7),(56,.height 8),(94585,.vote 1 2),(4273,.vote 3 4),(924,.vote 4 5),(106,.vote 6 7)],0x100000000177fa00100000000144b50010000000012ef0151000000001005900100000000166e30010000000010059001000000000feb3201000000000cd14001000000000e196001000000000aae6001000000000b371801000000000802c801000000000668a0010000000004ce78010000000004ce780100000000033450010000000003345001000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,159],⟨[0,1],[]⟩⟩,[(12180,.height 8),(31586,.vote 3 4),(25234,.vote 6 7),(4768,.wait 3 4 3),(4870,.successor 4),(5924,.both 5 6),(11036,.both 6 7),(4404,.successor 7)],0x10000000bb68d97410000000a66e047410000000a66e0474100000009f4461f61000000087eb4358100000007aaa5198100000007aaa51981000000076e6000c100000007536fdce1000000069d7cb3e1000000072ce79e410000000496adc24100000004c157cac1000000040b654f0100000005d80e314100000004f2fb8781000000030049cec1000000024a58ad8100000006df030bc100000003f2fb860100000003f30b292100000001bcf24001000000038da90f21000000016bd6f801000000016be37a81000000000000000,0x184000c001800380007000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,191],⟨[0,1],[]⟩⟩,[(12921,.height 8),(35327,.vote 3 4),(9622,.vote 5 6),(26083,.vote 6 7),(3978,.wait 3 4 3),(8330,.both 6 7),(3739,.successor 7)],0x10000000de1af5b010000000c7ab00ec10000000c7ab00ec10000000b3c953b610000000b053a08810000000a055d8b810000000a055d8b810000000905810e810000000b2240da310000000a226e29f100000009fe7a68010000000705c81481000000080590b9610000000705bd2ac100000005085664410000000409a60b5100000004063655a10000000306610a4100000007d609a4610000000510590551000000031418ee01000000020d65f40100000001ffae1041000000000000000,0x4800000900120001a600000000000000000004000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,223],⟨[0,1],[]⟩⟩,[(11257,.height 8),(40321,.vote 3 4),(4056,.vote 5 6),(38636,.vote 6 7),(203,.successor 4),(5527,.both 5 6)],0x10000000bf23ad6f10000000ab02a1bf10000000ab02a1bf100000009690c37610000000add20c461000000099b100961000000099b100961000000086a6d791100000008b69c8df100000007c0b409210000000716ecdbb100000005c36fadb1000000060f9b53310000000519b2ce61000000084bf08ba1000000069a28ef11000000050842ec0100000003c63231010000000553cdd72100000002a12efa6100000004cd8a983100000002842176010000000153809d61000000000000000,0x10000000000020000c20800000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,255],⟨[0,1],[]⟩⟩,[(10412,.height 8),(38693,.vote 3 4),(9773,.vote 5 6),(41121,.vote 6 7)],0x10000000cccc96c010000000ba2e5a8010000000ba2e5a8010000000a7901e4010000000b909d7b010000000a66b9b7010000000a66b9b701000000093cd5f301000000094f1e200100000008253a5c01000000094f1e200100000006fb56980100000006fb56980100000005d172d40100000005d172d40100000004a78f100100000004a78f1001000000037dab4c0100000005d172d401000000037dab4c01000000037dab4c010000000253c78801000000000000000,0x200000000000000000900000000000000000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,0,1,1,7,7,23,39],⟨[0,1],[2]⟩⟩,[(52282,.vote 1 2),(11709,.vote 3 4),(25589,.vote 4 5),(2908,.vote 6 7),(58,.both 3 4),(43,.nested 4 5),(62,.late 2 7),(7349,.late 2 8)],0x1000000083add7d810000000766f4eda100000006831f7d610000000695dfd2c100000006f17a274100000005bea6e961000000054cbc314100000004ecb5e3c100000003634746c10000000358971c0100000002b1a73ec100000002a6fabd810000000297c7d821000000028edfb481000000027d374ea100000002744f2b0100000001aba37a8100000001a4835e01000000000c6ef1c10000000005527ec10000000008e352d100000000038c34010000000003900e41000000000000000,0x400000000000040108800000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,23,39],⟨[0,1,2],[3]⟩⟩,[(51205,.vote 1 2),(13102,.vote 3 4),(24698,.vote 4 5),(3592,.vote 6 7),(55,.both 3 4),(41,.nested 4 5),(59,.late 3 7),(7250,.late 3 8)],0x1000000074d5891d1000000066ca5e211000000067f08bb2100000006d99e589100000005aae3ec71000000053a8a949100000004dbc2b8e1000000036bc916210000000361a6720100000002e5c6786100000002dba02ac100000002ad60e0f100000002a4eead8100000002745f5f71000000026bed2c0100000001a59aeec1000000019ed92c01000000000bda1821000000000514abe10000000008716c310000000003604201000000000360e161000000000000000,0x808000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,39],⟨[0,1,2,3],[]⟩⟩,[(186,.height 6),(4821,.height 7),(63448,.vote 1 2),(3599,.vote 3 4),(25055,.vote 4 5),(1185,.vote 5 6),(672,.both 3 4),(498,.nested 4 5),(535,.slope 6 7)],0x100000004085cbc81000000039b431e0100000003df15788100000002e7087e8100000002e7087e81000000026ffba10100000001e9cfc481000000016dfb6801000000018ba60901000000010fd7900100000001626ab18100000000fb39f70100000001ba920c0100000001535fe2010000000147cdbc0100000000f53f3401000000009067e901000000003de0b40100000000672afc8100000000294186010000000029474401000000000000000,0xed6d3b54d160ed1d0ed9743a881800000,9⟩,
  ⟨⟨[0,0,1,1,7,7,23,47],⟨[0,1],[2]⟩⟩,[(33532,.vote 1 2),(9068,.vote 3 4),(38175,.vote 4 5),(12817,.late 2 8),(6408,.slope 6 7)],0x10000000a5303540100000008e450d10100000007c58c054100000007e0e0cd01000000088a8faaa100000006722e4a0100000005ad2aa4a100000005037bc7010000000394c94401000000022616c10100000002dd6c5901000000016eb9d601000000022616c10100000000b7643e0100000002dd73ac01000000022616c101000000022616c101000000016eb9d601000000022600c801000000016eab3001000000000000000,0xd4800003000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,47],⟨[0,1,2],[3]⟩⟩,[(38079,.vote 1 2),(10278,.vote 3 4),(34640,.vote 4 5),(11335,.late 3 8),(5667,.slope 6 7)],0x1000000081dbb6a0100000006df8155c100000006f7ad1801000000078dbd396100000005b36113010000000505252f61000000046f150e01000000032ac9090100000001e67d040100000002889f5d01000000014453580100000001e67d040100000000a230ff010000000288a6b00100000001e67d040100000001e67d0401000000014453580100000001e6670b01000000014444b201000000000000000,0x188000060000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,47],⟨[0,1,2,3],[]⟩⟩,[(1850,.height 7),(55331,.vote 1 2),(19360,.vote 2 3),(12335,.vote 3 4),(10002,.vote 4 5),(498,.vote 5 6),(623,.slope 6 7)],0x10000000171f57901000000013d07ab010000000171f57901000000010819dd01000000010819dd0100000000d32c0f01000000009e3e41010000000069507301000000007b237001000000004635a2010000000069507301000000003462a501000000008c6b440100000000695073010000000069507301000000004635a201000000003578f7010000000023a5fa01000000000000000,0x34c0c2186c60ec8e8742060018000002,10⟩,
  ⟨⟨[0,0,1,1,7,7,23,55],⟨[0,1],[2]⟩⟩,[(48264,.vote 1 2),(1230,.vote 3 4),(35143,.vote 4 5),(3045,.both 3 4),(9049,.late 2 8),(3269,.slope 6 7)],0x100000006fd06e7e100000006008943f100000004f63c7271000000054d95c75100000004c649deb100000003f9d4ff11000000036ebca6b10000000354759a2100000003d46fdd3100000001f019f401000000035e7bb401000000014eabe4210000000287389d2100000000ed3519010000000376e8fe3100000001f019f4010000000287389d21000000014abbf80100000001d39ed4a100000000bb0dbe0100000000bb0aec21000000000000000,0x610000088000000000000000000061000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,55],⟨[0,1,2],[3]⟩⟩,[(49970,.vote 1 2),(11130,.vote 3 4),(29696,.vote 4 5),(2578,.vote 6 7),(30,.wait 3 4 3),(33,.late 3 7),(6562,.late 3 8)],0x1000000069ce9f28100000005d22a864100000005e11673810000000635a98fe1000000052362480100000004be0291e100000004678ec90100000003029a8a8100000002fcf88501000000047ad83f010000000301509481000000024b0a7ec1000000024658cf810000000237ea41410000000233389201000000017b3c650100000001777b0c010000000004b517210000000001e366010000000001e0ac81000000000000000,0x480280a0000020040000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,55],⟨[0,1,2,3],[]⟩⟩,[(41,.height 6),(1548,.height 7),(54708,.vote 1 2),(20754,.vote 2 3),(12515,.vote 3 4),(10390,.vote 4 5),(5,.vote 6 7),(38,.both 3 4)],0x1000000016b7253a1000000013f4fd54100000001691cc5e100000001105d0be100000001105d0be100000000e411a3c100000000922a6b51000000008b29000100000000e463774100000000892545c10000000063897571000000005db2d101000000008ab38e610000000084ddac01000000005d3ee381000000005893c8010000000005d9acb100000000025896010000000002558dc1000000000000000,0x34c4d241868e0d1c1120c108e7f0001030c11c2,16⟩,
  ⟨⟨[0,0,1,1,7,7,23,63],⟨[0,1],[2]⟩⟩,[(46243,.vote 1 2),(8491,.vote 3 4),(31846,.vote 4 5),(38,.late 2 7),(9130,.late 2 8),(4252,.slope 6 7)],0x100000007ba8a590100000006b43de90100000005adc32c0100000005c14ff801000000063aafca0100000004bb038801000000042e16ea0100000003b4b7180100000002ae6aa80100000001a81e380100000003b4b7180100000001a81e380100000001a81e380100000000a1d1c801000000022e3e280100000001a2ae9e0100000001a2ae9e0100000001171f140100000000f579cc01000000000000000,0x210000110000008000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,0,1,1,7,7,23,63],⟨[0,1,2],[3]⟩⟩,[(52323,.vote 1 2),(8903,.vote 3 4),(26534,.vote 4 5),(769,.late 3 7),(7903,.late 3 8),(3567,.slope 6 7)],0x100000006bab52f0100000005b01b870100000005c2998f010000000635685b0100000004ca7def010000000445311b0100000003d2624f0100000002da46af0100000001e22b0f0100000003d2624f0100000001e22b0f0100000001e22b0f0100000000ea0f6f0100000001f03740010000000174297001000000017429700100000000f81ba00100000000f81ba001000000000000000,0x40001000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,63],⟨[0,1,2,3],[5]⟩⟩,[(49228,.vote 1 2),(23614,.vote 2 3),(13868,.vote 3 4),(10499,.vote 4 5),(2090,.late 5 8),(701,.slope 6 7)],0x100000001a2321b010000000166667d010000000161f18f81000000010a7a9941000000012a9adf0100000000eecf410100000000b303a301000000007738050100000000eecf410100000000773805010000000077380501000000003b6c6701000000009ef55c0100000000773805010000000077380501000000004f7aae0100000000281c8e01000000000000000,0x24002110620803001000002,8⟩,
  ⟨⟨[0,0,1,1,7,7,23,63],⟨[0,1,2,3,5],[7]⟩⟩,[(51116,.vote 1 2),(22913,.vote 2 3),(13292,.vote 3 4),(10216,.vote 4 5),(1952,.late 7 8),(511,.slope 6 7)],0x1000000015b1219010000000156e88101000000010537fd01000000010537fd0100000000eb60590100000000b3877901000000007bae990100000000eb605901000000007bae9901000000007bae99010000000043d5b90100000000a4e8cc01000000007bae9901000000007bae99010000000052746601000000001d3d5a01000000000000000,0x900084014c1483001000002,8⟩,
  ⟨⟨[0,0,1,1,7,7,23,63],⟨[0,1,2,3,5,7],[]⟩⟩,[(97,.height 6),(737,.height 7),(52246,.vote 1 2),(26267,.vote 2 3),(14863,.vote 3 4),(5471,.vote 4 5),(320,.slope 6 7)],0x100000000a8f8d6010000000079400a010000000079400a01000000006163a4010000000049873e010000000031aad801000000006163a4010000000031aad8010000000031aad8010000000019ce7201000000002fb8cc010000000023ca99010000000023ca99010000000017dc66010000000017dc6601000000000000000,0x5183ffcc00600f403d843e00e0,19⟩,
  ⟨⟨[0,0,1,1,7,7,23,87],⟨[0,1],[2]⟩⟩,[(66878,.vote 1 2),(4604,.vote 5 6),(1338,.successor 1),(4756,.both 3 4),(2752,.successor 4),(5407,.both 5 6),(13566,.late 2 8),(700,.slope 3 4)],0x10000000a3fb7333100000008ebdef37100000008809138210000000847404a01000000076bc688e1000000061faf1a2100000005e84750e100000005c20aca910000000800dd73810000000568852921000000060eab44b1000000037654f9b1000000056896074100000002d041f4610000000870df2a5100000005697ae1f100000005698ff7a1000000030840b401000000033e691791000000014c219a61000000014c327881000000000000000,0x100000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,87],⟨[0,1,2],[3]⟩⟩,[(67778,.vote 1 2),(326,.vote 3 4),(3075,.vote 5 6),(1676,.successor 1),(5211,.both 3 4),(3151,.successor 4),(5211,.both 5 6),(1092,.successor 6),(12480,.late 3 8)],0x100000007f60d289100000007f5fd389100000007ae20525100000006b5edb4b10000000575ecf6b10000000575e4feb10000000545f9b29100000007862100610000000505f95ba100000005a5e07a910000000325ceced10000000505f95ba10000000285d909e10000000791b70fa100000004bea5dcd100000004bea5dcd1000000028ba0680100000003203ab5b10000000140177be10000000140177be1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,87],⟨[0,1,2,3],[]⟩⟩,[(1512,.height 7),(49340,.vote 1 2),(19522,.vote 2 3),(12699,.vote 3 4),(9151,.vote 4 5),(7767,.vote 5 6),(5,.both 3 4),(5,.both 5 6)],0x100000001aff9ffa10000000184ec8d0100000001afab5f810000000159702d810000000159702d81000000012e57f6a100000000d92530d100000000d812006100000001029fce7100000000ac59d8310000000082475c71000000008182cc210000000057e64091000000005721b041000000005721b04100000000568470010000000000c4905100000000004ea02100000000004ea021000000000000000,0x10001a50014008005002,9⟩,
  ⟨⟨[0,0,1,1,7,7,23,95],⟨[0,1],[2]⟩⟩,[(56725,.vote 1 2),(11990,.vote 3 4),(786,.vote 5 6),(2937,.successor 4),(8208,.both 5 6),(5271,.successor 6),(14083,.late 2 8)],0x10000000c23d582010000000a90ea890100000009945cddd1000000095b08b8810000000b5bdd72e1000000090e80ef0100000008360780e100000007e0dfce0100000007e0e7300100000006bdb0630100000005e8b0340100000003f0762c0100000003f079560100000002f45b44010000000690b1cb0100000004ec840a8100000002f4570c0100000001f83a080100000001f82f9a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,95],⟨[0,1,2],[3]⟩⟩,[(58714,.vote 1 2),(13344,.vote 3 4),(6,.vote 4 5),(2690,.successor 4),(7518,.both 5 6),(4828,.successor 6),(12899,.late 3 8)],0x100000009ae0224e100000008c6b01a6100000008922d06510000000a67e597a1000000084c15b7c10000000785cf65a10000000737cfef2100000007375ac97100000006036c350100000005697ed061000000039bab4661000000039bb191f100000002b4c5b3c10000000603626a21000000048289077100000002b4bd4f0100000001cdd38a0100000001cdcd48c1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,95],⟨[0,1,2,3],[]⟩⟩,[(1497,.height 7),(52241,.vote 1 2),(18665,.vote 2 3),(11553,.vote 3 4),(8477,.vote 4 5),(7564,.vote 5 6),(3,.both 5 6)],0x100000001ac2aea1100000001815b676100000001ac2aea1100000001568234110000000156823411000000012baf76810000000100cdb2d100000000d60385a100000001008de27100000000ab111e7100000000ab1e871100000000805459e10000000080f301310000000056070fc100000000807d11010000000055a8b60100000000002f2ce1000000000000000,0x400045311814c034c698200,8⟩,
  ⟨⟨[0,0,1,1,7,7,23,119],⟨[0,1],[2]⟩⟩,[(71508,.vote 1 2),(17694,.vote 3 4),(13,.both 3 4),(10785,.late 2 8)],0x10000000ad7e03d5100000009a35789e10000000857c85321000000086f34583100000008fcc38161000000073a2a24c10000000694628961000000060600a85100000004d4a4136100000004d23ecc01000000073ac9c16100000004d18e5d21000000039fae29d1000000039daf1901000000039fae29d1000000039daf1901000000026ab8404100000002691f66010000000000cc6d21000000000000000,0x20000000010000,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,119],⟨[0,1,2],[3]⟩⟩,[(73619,.vote 1 2),(17149,.vote 3 4),(18,.both 3 4),(9215,.late 3 8)],0x1000000083b8e40c10000000720431f8100000007347fd0b100000007accda2e1000000062c318581000000059e8bf4e100000005251a5f210000000421e3dbc1000000041e92b401000000062d0e85c1000000041d9e69410000000319b1a8210000000316ee07010000000319b1a8210000000316ee070100000002117f7481000000020f495a0100000000011b0d41000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,0,1,1,7,7,23,119],⟨[0,1,2,3],[5]⟩⟩,[(55144,.vote 1 2),(27132,.vote 2 3),(14824,.vote 3 4),(684,.vote 4 5),(319,.both 3 4),(1898,.late 5 8)],0x100000001a9cd0aa1000000017ea34831000000015bdb40c1000000011eae1c81000000013bdada41000000010f59a3710000000113fe632100000000d9357801000000013795b72100000000c84c126100000000d3e4ddf100000000a2e81a0100000000d3e4ddf100000000a2e81a010000000093cb58c1000000006c9abc010000000013984e61000000000000000,0x3800102020002,8⟩,
  ⟨⟨[0,0,1,1,7,7,23,119],⟨[0,1,2,3,5],[7]⟩⟩,[(56208,.vote 1 2),(26295,.vote 2 3),(14805,.vote 3 4),(760,.vote 4 5),(98,.both 3 4),(1834,.late 7 8)],0x1000000017fce0ba1000000017273c401000000012b4ef9c1000000012b4ef9c1000000011609c92100000000e3f1a5c100000000d1e27801000000013674b1c100000000ccb06f4100000000ac768021000000009d69da0100000000ac768021000000009d69da010000000074fb5a810000000068f13c010000000006050f41000000000000000,0x20000302020002,7⟩,
  ⟨⟨[0,0,1,1,7,7,23,119],⟨[0,1,2,3,5,7],[]⟩⟩,[(896,.height 7),(54482,.vote 1 2),(26814,.vote 2 3),(14103,.vote 3 4),(3276,.vote 4 5),(428,.wait 3 4 3)],0x100000000a97cac01000000008eb53401000000008eb53401000000008151780100000000a8a4b2c100000000668a000100000000839d8d01000000004e0c780100000000862ceb81000000004ce7800100000000862ceb81000000004ce7800100000000619244410000000033450001000000001ac99d01000000000000000,0x3851f8003ff600000000780,17⟩,
  ⟨⟨[0,0,1,1,7,7,23,127,2],⟨[0,1],[]⟩⟩,[(21720,.height 8),(44824,.vote 3 4),(11991,.wait 3 4 3),(21465,.nested 7 8)],0x100000016f5b6dde1000000140ef3344100000011a8d4d9410000001235fbd1910000000df0c1fd610000000dc0b40c810000000c8da4df010000000c10d322c100000013970b72210000000c2a5dd5010000000fca7b92c1000000097c3c6b010000000fd47a7e5100000009236c36410000000fd47a7e5100000009236c36410000000c11e98a81000000061c7a9781000000000e975a0100000016a5766ee100000013c5fe724100000011f452bc910000000d8656a4810000000bddc167c10000001363f9b7210000000bfe97c7010000000f901e2ac10000000950765d010000000fa8b4705100000008fef1d5410000000fa8b4705100000008fef1d5410000000bed6f298100000005ff4be381000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,127,3],⟨[0,1],[]⟩⟩,[(16201,.height 8),(64852,.vote 3 4),(2986,.vote 7 8),(15961,.nested 7 8)],0x100000013787ee241000000121b24ae0100000010527ed3010000000fd9778c410000000ebc0fe3610000000d97ca6a810000000cb3777d010000000b561d48c10000000b561d48c100000009147027010000000d97ca6a810000000914702701000000091470270100000006d2c30541000000091470270100000006d2c3054100000006d2c30541000000049115e381000000000dbba00100000011d67a8e010000000f9bab3c410000000d60dbea810000000b260c98c10000000b260c98c100000008eb3d47010000000d60dbea8100000008eb3d470100000008eb3d470100000006b06df54100000008eb3d470100000006b06df54100000006b06df54100000004759ea381000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,23,127,5],⟨[0,1],[]⟩⟩,[(15932,.height 8),(59108,.vote 3 4),(11602,.vote 7 8),(13358,.nested 7 8)],0x10000001217d312010000001050019e0100000011ce2e88010000000fa6d1d9810000000eb7f5c7410000000cc05eb6010000000d7f752b010000000b58187c810000000b58187c810000000930bbce010000000d7f752b010000000930bbce010000000930bbce0100000007095f1f810000000930bbce0100000007095f1f8100000007095f1f8100000004e202710100000000934914010000000eedc124010000000d1008ff810000000b3250db01000000095498b681000000095498b6810000000776e092010000000b3250db010000000776e092010000000776e092010000000599286d810000000776e092010000000599286d810000000599286d8100000003bb704901000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,23,127,7],⟨[0,1],[]⟩⟩,[(16369,.height 8),(59716,.vote 3 4),(9937,.vote 7 8),(13978,.nested 7 8)],0x1000000128f9d930100000010bb4b700100000010bb4b70010000001012e8bf810000000ee6f94d010000000d12a72a010000000d12a72a010000000ba24f82810000000ba24f8281000000096a02e4010000000dda9c2101000000096a02e401000000096a02e4010000000731b64581000000096a02e4010000000731b645810000000731b6458100000004f969a7010000000088d06a010000000dab3ee28100000009c3760f8100000009c3760f8100000007cf91a6010000000bb75a790100000007cf91a60100000007cf91a60100000005dbad3c8100000007cf91a60100000005dbad3c8100000005dbad3c8100000003e7c8d301000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,23,127,9],⟨[0,1],[]⟩⟩,[(9304,.height 8),(28043,.vote 1 2),(29303,.vote 3 4),(29216,.vote 7 8),(4135,.nested 7 8)],0x10000000b175b9c410000000a0d2b14410000000a0d2b144100000008f430d7a10000000a65e5500100000008165d6d8100000008165d6d8100000006ee997c410000000695df408100000005c6d58b0100000007db369b0100000005c6d58b01000000057ce503e1000000049f1199c1000000057ce503e1000000049f1199c10000000463eac74100000003774da8810000000127c5c601000000049f0872010000000377465581000000037746558100000002e3654741000000024f843901000000024f84390100000001bba32ac100000001bba32ac10000000127c21c81000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,0,1,1,7,7,23,127,11],⟨[0,1],[]⟩⟩,[(7176,.height 8),(44509,.vote 1 2),(20831,.vote 3 4),(24294,.vote 7 8),(3189,.nested 7 8)],0x1000000088df2d4c100000007c0a43cc100000007a9d5010100000006e7ee06e100000007d7737881000000063cd64881000000060f37d1010000000558b874c100000005144ac18100000004749aa101000000060f37d10100000004749aa101000000043b948ba100000003907ccd41000000043b948ba100000003907ccd410000000362de55c100000002ac5ef98100000000e423520100000002ac490081000000023a3cd5c100000001c830ab0100000001c830ab010000000156248041000000015624804100000000e4185581000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,127,13],⟨[0,1],[]⟩⟩,[(9336,.height 8),(34984,.vote 1 2),(28773,.vote 3 4),(22758,.vote 7 8),(4149,.nested 7 8)],0x10000000b0373c90100000009f858e1010000000a1605ecc100000008fc147ee100000009f858e10100000007e2231101000000081d7d288100000006f4b534c1000000069bae118100000005cbed410100000007e223110100000005cbed41010000000581bca3a100000004a3254d410000000581bca3a100000004a3254d410000000467cb35c1000000037a5d59810000000128cd7201000000037a47608100000002e5e625c1000000025184eb01000000025184eb0100000001bd23b04100000001bd23b0410000000128c27581000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,127,15],⟨[0,1],[]⟩⟩,[(8755,.height 8),(37914,.vote 1 2),(25426,.vote 3 4),(24015,.vote 7 8),(3891,.nested 7 8)],0x10000000a53fc5a01000000095980d101000000095980d101000000086cef9921000000095980d101000000076489bf01000000076489bf010000000685e2d841000000063264f181000000056f92ad01000000076489bf01000000056f92ad010000000529ff176100000004594281c10000000529ff176100000004594281c10000000421993d410000000342f25681000000011652000100000002b7c3d841000000022c9cad01000000022c9cad0100000001a17581c100000001a17581c100000001164e5681000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,127,23],⟨[0,1],[]⟩⟩,[(20630,.height 8),(58213,.vote 3 4),(4152,.vote 7 8),(17004,.nested 7 8)],0x10000001682c9700100000014348ece0100000014348ece0100000011e6542c0100000012376902010000000fe92e60010000000fe92e60010000000d9af3be010000000eb6bcab010000000beee2c8010000000f98198a010000000afba446010000000beee2c801000000092708e5010000000beee2c801000000092708e501000000092708e501000000065f2f020100000000cf7b3c010000000be08d590100000009807114010000000980711401000000072054cf010000000980711401000000072054cf01000000072054cf0100000004c0388a01000000000000000,0x2000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,127,31],⟨[0,1],[]⟩⟩,[(7180,.height 8),(48809,.vote 1 2),(17110,.vote 3 4),(8275,.vote 5 6),(15435,.vote 7 8),(3191,.nested 7 8)],0x1000000084ab16c81000000077d458881000000077d45888100000006afd9a481000000084ab16c8100000006afd9a48100000006afd9a48100000005e26dc08100000005d7044de100000005597a8c4100000005e26dc081000000044795f881000000043c2c85e10000000390fcf9c1000000043c2c85e10000000390fcf9c10000000363572f4100000002acbe308100000000e4409e01000000023a98634100000001565b6ec100000001565b6ec100000000e43cf481000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,127,39],⟨[0,1],[]⟩⟩,[(15116,.height 8),(26388,.vote 3 4),(34783,.vote 4 5),(10276,.vote 7 8),(6718,.nested 4 5),(6718,.nested 7 8)],0x100000010e4c03b010000000f344757010000000f344757010000000e13f586810000000d83ce73010000000bd3558f010000000bd3558f010000000a52e9b181000000087263c7010000000709fe6cc100000010e4b195010000000b43237f010000000962a13e0100000007821b53810000000709fe6cc100000005a199128100000007821b538100000005a195690100000001e089940100000009628b450100000005a186c30100000003c104820100000002d0c3618100000002d0c3618100000001e0824101000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,127,47],⟨[0,1],[]⟩⟩,[(9483,.height 8),(14177,.vote 1 2),(23969,.vote 3 4),(39214,.vote 4 5),(8942,.vote 7 8),(4215,.nested 7 8)],0x10000000be4b187410000000ad561f6410000000ad561f64100000009c61265410000000ad561f64100000008b6c2d44100000008b6c2d44100000007a773434100000006a23054010000000597e713e10000000801e4f30100000005e345d1010000000597e713e100000004b5d05ac10000000588d421410000000479849041000000047984904100000003885ae481000000012d6ff801000000025af5e90100000001c4386ec1000000012d7af481000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,0,1,1,7,7,23,127,55],⟨[0,1],[]⟩⟩,[(8755,.height 8),(16480,.vote 1 2),(19717,.vote 3 4),(43968,.vote 4 5),(7189,.vote 7 8),(3891,.nested 7 8)],0x10000000afaf9fc410000000a007e73410000000a007e7341000000090602ea410000000a007e7341000000080b876141000000080b87614100000007110bd841000000063264f1810000000529ff1761000000072ce07a810000000537e96881000000056f92ad0100000004594281c10000000529ff17610000000421993d4100000004594281c10000000342f256810000000116520001000000022c9cad0100000001a17581c100000001a17581c100000001164e5681000000000000000,0x1000000100000001000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,127,63],⟨[0,1],[]⟩⟩,[(5664,.height 8),(38387,.vote 1 2),(12730,.vote 3 4),(33845,.vote 4 5),(7286,.vote 7 8),(2088,.nested 7 8)],0x1000000073009ce01000000068dfd6e01000000068dfd6e0100000005ebf10e01000000068dfd6e010000000549e4ae010000000549e4ae0100000004a7d84e01000000040ac65801000000036b372d0100000004b6c78c010000000372aecc01000000036b372d0100000002df91aa010000000363bf8e0100000002c1b32e0100000002c1b32e01000000022e960c0100000000cc9ed00100000000e004a2010000000095586c01000000000000000,0x400000000000000000000000000000000000000100000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,23,127,87],⟨[0,1],[]⟩⟩,[(4184,.height 7),(4184,.height 8),(53504,.vote 1 2),(14654,.vote 3 4),(1503,.vote 4 5),(15083,.vote 5 6),(6889,.vote 7 8)],0x100000009db1b870100000008ebb2770100000008ebb2770100000007fc496701000000099a9b138100000007bbc8f38100000007bbc8f38100000006cc5fe381000000068bdf7001000000059c766001000000068bdf700100000004ad0d500100000004ad0d500100000003bda4400100000004ad0d500100000003bda4400100000003bda4400100000002ce3b300100000000ef69100100000001ded2200100000001671d980100000001671d980100000000ef691001000000000000000,0x40000040000000000010000000800000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,127,95],⟨[0,1],[]⟩⟩,[(2258,.height 7),(2917,.height 8),(33059,.vote 1 2),(10427,.vote 3 4),(20466,.vote 4 5),(24603,.vote 5 6),(6270,.vote 7 8)],0x100000007038ca501000000066f7dd001000000066f7dd00100000005db6efb01000000066f7dd0010000000547602601000000054760260100000004b3515101000000041f427c01000000038b33a701000000041f427c0100000002f724d20100000002f724d201000000026315fd0100000002f724d201000000026315fd01000000026315fd0100000001cf07280100000000a6e97e0100000000c1ce42010000000081342c01000000000000000,0x400000000000000000001000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,127,119],⟨[0,1],[2]⟩⟩,[(5733,.vote 1 2),(27091,.vote 3 4),(28963,.vote 7 8),(19107,.late 2 8),(19107,.late 2 9)],0x10000002ab51cf401000000266fcd420100000021d9009981000000222a7d900100000020424645310000001de52dde010000001b99c789c1000000199fde2c01000000199fde2c01000000155a8e7a010000001de52dde01000000155a8e7a01000000155a8e7a0100000011153ec801000000155a8e7a0100000011153ec80100000011153ec8010000000ccfef160100000004454fb2010000000667f78b0100000004454fb201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,127,119],⟨[0,1,2],[3]⟩⟩,[(16205,.vote 1 2),(26963,.vote 3 4),(24452,.vote 7 8),(16190,.late 3 8),(16190,.late 3 9)],0x1000000209197d4010000001cae256f010000001cf331a0010000001d3c7b93610000001954cb6c01000000176312398100000015b665380100000015b66538010000001217ff04010000001954cb6c010000001217ff04010000001217ff04010000000e7998d0010000001217ff04010000000e7998d0010000000e7998d0010000000adb329c01000000039e663401000000056d994e01000000039e663401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,127,119],⟨[0,1,2,3],[]⟩⟩,[(1229,.height 7),(211,.height 8),(60070,.vote 1 2),(23167,.vote 2 3),(13616,.vote 3 4),(1705,.vote 4 5)],0x1000000017edcb2010000000155a9d201000000017edcb201000000012c76f201000000012c76f201000000010344120100000000da11320100000000b0de5201000000010344120100000000b0de520100000000b0de52010000000087ab720100000000b0de52010000000087ab72010000000087ab7201000000005e789201000000000c12d20100000000697c6501000000004652ee01000000000000000,0x2,7⟩,
  ⟨⟨[0,0,1,1,7,7,23,127,127],⟨[0,1],[2]⟩⟩,[(32356,.vote 1 2),(26036,.vote 3 4),(10402,.vote 7 8),(15603,.late 2 8),(15603,.late 2 9)],0x100000022e01bb4010000001f634c22010000001ba3f141810000001be67c90010000001d839eb1c10000001869acfe010000001689ff8dc100000014ecdd6c0100000014ecdd6c0100000011700dda010000001869acfe0100000011700dda0100000011700dda010000000df33e480100000011700dda010000000df33e48010000000df33e48010000000a766eb601000000037ccf9201000000037ccf9201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,127,127],⟨[0,1,2],[3]⟩⟩,[(38223,.vote 1 2),(26027,.vote 3 4),(8938,.vote 7 8),(13406,.late 3 8),(13406,.late 3 9)],0x10000001af7e0940100000017bf9aff0100000017f8c7a001000000195bbdc98100000014f9aeac01000000135d8be18100000011fa95b80100000011fa95b8010000000efb7cc40100000014f9aeac010000000efb7cc4010000000efb7cc4010000000bfc63d0010000000efb7cc4010000000bfc63d0010000000bfc63d00100000008fd4adc0100000002ff18f40100000002ff18f401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,127,127],⟨[0,1,2,3],[]⟩⟩,[(1295,.height 7),(265,.height 8),(61468,.vote 1 2),(23047,.vote 2 3),(13925,.vote 3 4)],0x100000001743816010000000147964e010000000174381601000000011af48601000000011af4860100000000ee52be0100000000ee52be0100000000c1b0f601000000011af4860100000000c1b0f60100000000c1b0f60100000000950f2e0100000000c1b0f60100000000950f2e0100000000950f2e0100000000686d6601000000000f29d601000000004a19ba01000000000000000,0x20000000000002,7⟩,
  ⟨⟨[0,0,1,1,7,7,23,127,255],⟨[0,1],[2]⟩⟩,[(25110,.vote 1 2),(35146,.vote 3 4),(4706,.successor 1),(35038,.late 2 9)],0x100000024009d2001000000209cceec01000000209cc3f1810000001d3900b801000000209cc96ec100000019d532840100000019d52d06c10000001671645001000000177eabdc01000000139439e2010000001b691dd601000000139439e201000000139439e2010000000fa9c7e801000000139439e2010000000fa9c7e8010000000fa9c7e8010000000bbf55ee0100000007d4e3f401000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,0,1,1,7,7,23,127,255],⟨[0,1,2],[3]⟩⟩,[(32712,.vote 1 2),(33720,.vote 3 4),(3975,.successor 1),(29593,.late 3 9)],0x10000001b8b559a010000001b8b5bb68100000018ae65c4010000001b8b5a7da100000015d175ee0100000015d17ad1a100000012f486180100000013d7f9a20100000010895007010000001726a33d01000000108950070100000010895007010000000d3aa66c0100000010895007010000000d3aa66c010000000d3aa66c0100000009ebfcd101000000069d533601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,127,255],⟨[0,1,2,3],[]⟩⟩,[(1762,.height 8),(63083,.vote 1 2),(21427,.vote 2 3),(13729,.vote 3 4)],0x100000001c5b3760100000001934a300100000001c5b376010000000160e0ea010000000160e0ea01000000012e77a401000000012e77a40100000000fc0e5e010000000160e0ea0100000000fc0e5e0100000000fc0e5e0100000000c9a5180100000000fc0e5e0100000000c9a5180100000000c9a5180100000000973bd2010000000064d28c01000000000000000,0x20000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,2,2],⟨[0,1],[]⟩⟩,[(22380,.height 8),(26057,.vote 6 7),(11849,.vote 6 8),(6469,.vote 7 8),(5530,.wait 5 6 5),(11384,.nested 6 7),(15006,.nested 7 8),(1325,.slope 5 6)],0x10000001a47921f11000000170a849291000000155d86e80100000013ccb038a1000000155c46034100000013f71c4c01000000127d993b0100000010c8e5ec4100000010c8e5ec410000000da3bab3e10000000ed58587010000000c5c977f810000000c5c977f8100000009e3a97801000000083da97fa100000004f1cd690100000011370266910000000ecce9fa910000000c620ac1210000000c8c76d4810000000a313595410000000a3135954100000007deff7d61000000083dd530010000000697dc49010000000697dc490100000004f1e36201000000041ed6b56100000001a5f194010000001136e171110000000eccccae910000000c61f11ea10000000c8c5d32010000000a311f9c410000000a311f9c4100000007deed2de1000000083dbf37010000000697c9f9810000000697c9f98100000004f1d4bc01000000041ecd8da100000001a5ea410100000009b75628c100000008203686c10000000697ee118100000006c7a94e81000000053f60d941000000053f60d94100000003c0238b61000000034c0074010000000279005701000000027900570100000001a6003a0100000001a5ed6381000000000000000,0x1cf800000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,2,3],⟨[0,1],[]⟩⟩,[(19214,.height 8),(33410,.vote 6 7),(18259,.vote 7 8),(4536,.wait 5 6 5),(9281,.nested 6 7),(14248,.both 7 8),(1052,.slope 5 6)],0x1000000153354fff100000012cb3b713100000011ac2c7591000000102692595100000011b1a145e100000010495f24810000000f4cc299010000000db1859dc10000000db1859dc10000000b21983ce10000000c18e424010000000a14be10410000000a14be1041000000081097fc8100000006b87cd6c100000004084bd5010000000b7ae8e6c100000009bee0dd810000000810800d010000000912d681c1000000076475b141000000076475b14100000005c12307c10000000560528b81000000047aef3d41000000047aef3d41000000035c3363a1000000035c378ac100000001581465010000000c12d578310000000a1a3692d10000000a3d035e0100000008513409c100000008513409c1000000066d50db6100000006b8929001000000056076aec1000000056076aec100000004085acd81000000035c49da410000000158230b0100000006a013ff410000000560563081000000058888b7810000000448cae8c10000000448cae8c10000000310f93fe100000002b0296f0100000002041f134100000002041f1341000000015814b7810000000158180a01000000000000000,0x2003ceb0000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,2,5],⟨[0,1],[]⟩⟩,[(18452,.height 8),(35451,.vote 6 7),(18167,.vote 7 8),(4594,.wait 5 6 5),(8903,.nested 6 7),(13678,.both 7 8),(755,.slope 5 6)],0x10000001443c25fe100000011d766bb410000001146ad01210000000f8f012cd1000000110c5bac010000000f78b949410000000ef95d86c10000000d35750dc10000000d35750dc10000000ac5212d010000000ba07bf24100000009b066454100000009b066454100000007c0509841000000067597ffb100000003e0253e410000000b252c4b71000000095e31133100000007c04d441100000008b8d4ebf1000000071af11cd1000000071af11cd1000000059a376da1000000052adb1e41000000044e5d3161000000044e5d3161000000033ac52191000000033ac83151000000014ab232c10000000ad132036100000009bedf487100000009293ba261000000080aac42c1000000080aac42c1000000063fb17b610000000675b32741000000052af693a1000000052af693a100000003e03a0001000000033ada80d1000000014ac0d8c1000000052ae3ad01000000042a69b881000000042a69b8810000000304cf5d810000000295709d0100000001f01475c100000001f01475c1000000014ab84e81000000014abac181000000000000000,0x2003ceb000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,2,7],⟨[0,1],[]⟩⟩,[(18296,.height 8),(36233,.vote 6 7),(17782,.vote 7 8),(4576,.wait 5 6 5),(8827,.nested 6 7),(13561,.both 7 8),(726,.slope 5 6)],0x1000000141903304100000011b1e844b100000010e19b3c910000000f6e7408f100000010da7fba810000000f588657e10000000ea13850c10000000d1a377ba10000000d1a377ba10000000aafa8f8e10000000b8794ff61000000099ba6ca81000000099ba6ca8100000007afb895a10000000667c125d100000003d7dc2be10000000b0d4cbbb1000000094a26f57100000007afcd3e8100000008a62a5e31000000070bd0a741000000070bd0a741000000058fe80bb1000000051fe47c2100000004453e3e3100000004453e3e310000000333eea6e10000000333e51bc10000000147f8f0a100000009aa93ce2100000007fa53b92100000007fa53b9210000000633c1aeb10000000667b13ce1000000051fbf8051000000051fbf805100000003d7cdc3c10000000333d2cc410000000147ea4aa1000000051fdd1781000000042294d941000000042294d94100000002fff7f421000000028ff25d0100000001ebf5c5c100000001ebf5c5c10000000147f92e810000000147f18c01000000000000000,0x803ced800000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,2,9],⟨[0,1],[]⟩⟩,[(17364,.height 8),(39929,.vote 6 7),(16458,.vote 7 8),(4568,.wait 5 6 5),(8368,.nested 6 7),(12866,.both 7 8),(447,.slope 5 6)],0x100000013010f0a6100000010b95ce2c10000000ff3d84b410000000e6330ce11000000105d7f55310000000ed40413010000000e26333bc10000000c7d8608c10000000c3e6501a10000000a37c311810000000aafe8f7b1000000092047008100000008ea2ab141000000074d01a64100000006156dbf3100000003a676f1c10000000b6722f16100000009bb2f47610000000811a10c810000000834269ae100000006b167851100000006d14823810000000559d373610000000519caff21000000040e6f7fe1000000040c3bb4f1000000030ad12791000000030ab54b1100000001377cfb410000000a480e6cf1000000095a51a86100000008ac80d121000000079f921bc100000005f58da22100000004de11912100000003a68ab481000000030ab54b1100000001377cfb4100000005181c390100000003f91b2a0100000002ead52e0100000001d3591d01000000013790be0100000001377a7401000000000000000,0x40003ced80000000000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,2,11],⟨[0,1],[]⟩⟩,[(17282,.height 8),(40274,.vote 6 7),(16320,.vote 7 8),(4556,.wait 5 6 5),(8328,.nested 6 7),(12805,.both 7 8),(435,.slope 5 6)],0x100000012ea8decc100000010a59e6fb10000000fd9b2f0d10000000e524619b10000001006f396d10000000ec2a3ed010000000ddfcc9cc10000000c6f0125610000000c302cbd910000000a2c36e5810000000aa30c4a3100000009154bf3c100000008df7151a100000007443a52a1000000060e29d53100000003a21710610000000b594ecaf100000009af6325f10000000807e43741000000082a32223100000006a95242e100000006c99f4a5100000005541bdf3100000005139dea5100000004098551310000000407559d9100000003072276a10000000307169ce1000000013607b021000000094f8154710000000796e264e100000005ef1bfd1100000004d8310b5100000003a22342410000000307169ce1000000013607b0210000000512666c0100000003f4cb548100000002e808c4c100000001d11dd301000000013613e20100000001360a6701000000000000000,0x103ced800000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,2,13],⟨[0,1],[]⟩⟩,[(16917,.height 8),(40801,.vote 6 7),(16725,.vote 7 8),(4563,.wait 5 6 5),(8147,.nested 6 7),(12532,.both 7 8),(315,.slope 5 6)],0x10000001282746c010000001049d4a8810000000f90b04f910000000e0a46b5e10000000fb694a9a10000000e44579c410000000dcfcc67c10000000c325108a10000000bf4d38b6100000009fe2feab10000000a6aa2bce100000008e51a0ac100000008b0655641000000071daf770100000005ee14d271000000038eda4f810000000b256493b1000000098493dd7100000007dd26cda100000008000bee110000000685d467b100000006ab82b091000000053fb5dfe100000004f89fc00100000003f4058f0100000003f1eba24100000002f704d04100000002f7099031000000012f9e1a81000000087984f0810000000773d89ea100000005d7868df100000004be70ae01000000038ed5278100000002f7099031000000012f9e1a8100000003e4fe4f2100000002e07b4bb100000001c7656bc1000000012f98f281000000012f9cbf41000000000000000,0x2079db0000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,2,15],⟨[0,1],[]⟩⟩,[(16873,.height 8),(40975,.vote 6 7),(16662,.vote 7 8),(4556,.wait 5 6 5),(8126,.nested 6 7),(12499,.both 7 8),(309,.slope 5 6)],0x100000012766147f1000000103f3c00010000000f7f6781310000000e012d18110000000f9f4263b10000000e3b2074210000000d9250fa410000000c2a7dc9210000000bed29bf7100000009f7f082410000000a63be620100000008df364ec100000008aaa521e10000000718f8c36100000005ea26f781000000038c7daca10000000b1e275901000000097e67768100000007d814504100000007fadb836100000006819e3dd100000006a7790b21000000053cad88d100000004f56efbb100000003f17abad100000003ef6357e100000002f51c5ed100000002f519acd1000000012ed970e1000000076f1805a100000005d3f7773100000004bb3d43b1000000038c6c70c100000002f5075d51000000012ecacae100000003e2b7a50100000002defc7c0100000001c6424881000000012ed6db01000000012ed4b301000000000000000,0x41e76c00000000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,2,23],⟨[0,1],[]⟩⟩,[(16005,.height 8),(43435,.vote 6 7),(16388,.vote 7 8),(4372,.wait 5 6 5),(7706,.nested 6 7),(11855,.both 7 8),(239,.slope 5 6)],0x1000000117cc7c2e10000000f62d3a1310000000eace6e0e10000000d4b5ff6310000000eb35357510000000d617d3c610000000cc16537010000000b5344b8310000000b8d6fd3a1000000097901784100000009db6f4ea10000000838f03261000000086acc00c100000006bbd5f0e1000000059c873da1000000035de9d1210000000a7a2096c100000008efce8b410000000771381d4100000007d1b1f02100000006531b8221000000062c49e23100000004fbda781100000004b469f47100000003bbca1b8100000003bdc2f81100000002ce51f03100000002ce4a7f31000000011f52d2610000000710248a21000000058b5f97f1000000047d2a2071000000035ddd79c100000002ce382fb1000000011f442c6100000003b258050100000002bd35290100000001aeffb181000000011f552101000000011f4f2d01000000000000000,0x41f5ed80000000000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,31,2,31],⟨[0,1],[]⟩⟩,[(14972,.height 8),(46526,.vote 6 7),(15954,.vote 7 8),(4399,.both 5 6),(7088,.nested 6 7),(11030,.both 7 8),(31,.slope 5 6)],0x1000000106070f4610000000e6a3274810000000dc242df510000000c6ee5ff510000000dd79d3d910000000c9a197b610000000c0650e3a10000000aad1b18b10000000aad1b18b100000009057699f1000000092e4dd7d100000007b6cda1f100000007b6cda1f1000000065fbf5121000000054fcde401000000032fdb1b410000000a161cdf4100000008a7d839410000000736931d91000000075835029100000005f33079c100000005f33079c100000004c5ac584100000004668775910000000377011991000000037701199100000002a7eca2a100000002a7eca2a1000000010ff3b3c1000000054da1a4d1000000032fe435e100000002a7eca2a1000000010ff3b3c100000002a5c06371000000010ffcce61000000010ffcce61000000000000000,0x8faf3b00000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,31,2,39],⟨[0,1],[]⟩⟩,[(14349,.height 8),(7103,.vote 5 6),(47365,.vote 6 7),(17255,.vote 7 8),(338,.successor 5),(4390,.nested 6 7),(9200,.both 7 8)],0x100000010ea4e31b10000000f1d0803310000000ea9b316810000000d51c723210000000eb290acc10000000d6427e9010000000cfea9fa010000000ba08d50810000000ba08d50810000000a150c2b410000000b09af00010000000932bbc4810000000932bbc481000000075bc88901000000044ad9aa0100000003ade212010000000878e7808100000007489773010000000621f2fb8100000006ab97cc810000000584f355010000000584f3550100000004e1d4c98100000004e7f8cf010000000416a1be810000000416a1be810000000310f8c24100000001d6f56e010000000139fae8010000000621c3600100000004e7cd988100000004e7cd988100000003add7d1010000000139ec42010000000273fe9a0100000001d6fef38100000001d6fef3810000000139ff4d01000000000000000,0xf769e0000000000000000000000000000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,2,47],⟨[0,1],[]⟩⟩,[(13818,.height 8),(7279,.vote 5 6),(47944,.vote 6 7),(17545,.vote 7 8),(326,.successor 5),(4227,.nested 6 7),(8860,.both 7 8)],0x1000000104d824e510000000e914ec7510000000e224028b10000000cd3ab80310000000e33d8f4010000000cf1cf1b810000000c901429810000000b3eef46810000000b38b9684100000009c8598cc10000000a726cb2a100000008db7f45c100000008b63c10410000000715fdd6010000000422397e41000000038afaf68100000008b640880100000007913bb6c100000006758a9781000000066c36e581000000055085c64100000005a7c8288100000004b95a6f01000000050582898100000003efbfbd8100000003fcde558100000002f3ced10100000001c581bac1000000012e4ec58100000004b96b9281000000038b118581000000012e5d6b8100000001c58205c1000000012e56ae81000000000000000,0xf769e000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,2,55],⟨[0,1],[]⟩⟩,[(13613,.height 8),(7098,.vote 5 6),(48586,.vote 6 7),(17491,.vote 7 8),(321,.successor 5),(4164,.nested 6 7),(8728,.both 7 8)],0x1000000100c3faf910000000e56a40a110000000de93d17a10000000ca16c70c10000000df5bf22c10000000cb87b21810000000c583504810000000b0c0e8f010000000b122cbd8100000009a01bb6c10000000a4acfc841000000089535f00100000008b9eb070100000006fb23e9010000000412925e81000000037d95ad0100000008952a6c8100000007747d0e81000000065cfec38100000006a890fa81000000059112af81000000053c51658100000004a766d68100000004f279a28100000003edc1d7c100000003e0d18d8100000002e89e184100000001bed20b810000000129dc8f0100000004a7671281000000037d8e3c010000000129dc8f0100000001bebfad010000000129d51e01000000000000000,0x1eed3c000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,2,63],⟨[0,1],[]⟩⟩,[(13264,.height 8),(7052,.vote 5 6),(49197,.vote 6 7),(17621,.vote 7 8),(308,.successor 5),(4056,.nested 6 7),(8502,.both 7 8)],0x10000000fa35996110000000df8f982310000000d8e6882210000000c4d5ba4810000000d9e8f78110000000c69687de10000000c0ba136210000000ac7d846010000000ac7d846010000000967319cd100000009ff8648a1000000085df610c1000000085df610c100000006ce46bac100000003f7aed3a10000000367648741000000089f1888210000000785ccd021000000066e98a341000000067f51faa1000000056ed61ea1000000056ed61ea10000000488af79e100000004e4feb0d100000003d482d4d100000003d482d4d100000002d5e7dab100000001b36a87e100000001229de7c100000003666d0381000000012228b7c100000001221b9401000000000000000,0x7bb4f0000000000000000000000000000000000000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,2,95],⟨[0,1],[]⟩⟩,[(11329,.height 8),(54153,.vote 6 7),(21880,.vote 7 8),(3933,.wait 5 6 5),(2493,.nested 6 7),(6212,.wait 7 8 7)],0x10000000c94024b110000000b2d61aed10000000adef7bcb100000009c2df7aa10000000afd9f4de100000009ed4008c100000009a83ef64100000008912d70e100000008912d70e100000007616de851000000071826ea0100000006220c74c100000006220c74c1000000052bf1ff8100000005435ec6b1000000033fbd150100000006374c6d61000000054bbe4da1000000046abe324100000004d0b654e100000003efb6398100000003efb63981000000035381cfe1000000027e85ea0100000002037df14100000002037df141000000018875f88100000002a1b17df10000000124cc0e01000000026760a3b100000000f624f90100000000f62856c1000000000000000,0x2f3d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,2,127],⟨[0,1],[]⟩⟩,[(11160,.height 8),(3701,.vote 5 6),(58424,.vote 6 7),(21386,.vote 7 8),(5330,.wait 7 8 7)],0x10000000d5e9346310000000c10fb38710000000bf07902a10000000abc2af7810000000c007952a10000000ad6a3b3410000000aba0827c100000009890ba58100000009890ba58100000008686d9a01000000091f28b68100000007d190a8c100000007d190a8c10000000683f89b01000000048f94b18100000003e8c87f81000000058d03f67100000004e637c4710000000438335f410000000452ac1b0100000003abdfe90100000003abdfe901000000033a052e810000000341fcfa01000000029b30c801000000029b30c80100000001f464960100000001f4649601000000014d986401000000014d97b781000000000000000,0x3b4700000000000008000000040000000000000000002000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,2,130],⟨[0,1],[]⟩⟩,[(30163,.height 8),(6667,.nested 5 7),(42773,.nested 6 7),(20397,.successor 7)],0x10000002da5604c81000000269d3874810000001e127471810000001f95109c810000001d7641df010000001f95109c810000001842b1be81000000188ce8c481000000188ce8c4810000001184c0ec8100000019be651d0100000013a4ab7a4100000013a4ab7a410000000d8af1d7810000000374713c8100000001577e9201000000350bb68e210000002d0c318421000000250cac7a21000000250cac7a210000001d0d2770210000001d0d277021000000150da266210000001e732bf701000000176215224100000017621522410000001050fe4d81000000050e985221000000022ed0a4010000002b4d88ba8100000024656c02810000001d7d4f4a810000001d7d4f4a81000000169532928100000016953292810000000fad15da8100000017e6ba0b0100000011ed0b884100000011ed0b88410000000bf35d058100000001dcdc6a81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,7,31,2,131],⟨[0,1],[]⟩⟩,[(30076,.height 8),(6667,.nested 5 7),(42774,.nested 6 7),(20483,.successor 7)],0x10000002da011a8010000002697ef4e410000001e07694b810000001f8fccf4810000001d6acd6fe10000001f8fccf48100000018387ea9010000001887aa9ac10000001887aa9ac1000000117f88410100000019b93ec101000000139f8a9c81000000139f8a9c810000000d85d67801000000036f438d8100000001526e2f0100000034e1db39210000002ce7401e6100000024eca503a100000024eca503a10000001cf209e8e10000001cf209e8e100000014f76ece210000001e559e0c0100000017497126810000001749712681000000103d44410100000005023898a10000000224ea7601000000246599c9410000001d7d73e9810000001d7d73e98100000016954e09c100000016954e09c10000000fad282a0100000017e6deaa0100000011ed26ff8100000011ed26ff810000000bf36f550100000001dcdc6a81000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,2,135],⟨[0,1],[]⟩⟩,[(29688,.height 8),(6680,.nested 5 7),(42768,.nested 6 7),(20864,.successor 7)],0x10000002d887e80010000002680829a010000001dd66f74010000001f7886b4010000001d38005f010000001f7886b401000000180b51b80100000018708ace0100000018708ace0100000011688ee801000000199ffb78010000001386e4cc010000001386e4cc010000000d6dce20010000000358971c01000000013ba0c80100000034298289010000002c44a7ab01000000245fcccd01000000245fcccd010000001c7af1ef010000001c7af1ef0100000014961711010000001dd0c0600100000016dacabc0100000016dacabc010000000fe4d5180100000004cc61550100000001f8e9d0010000001d7f624c010000001696fc56010000001696fc56010000000fae96600100000017e602f00100000011ec82340100000011ec8234010000000bf301780100000001ddca7401000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,7,31,2,139],⟨[0,1],[]⟩⟩,[(29087,.height 8),(6556,.nested 5 7),(42902,.nested 6 7),(21455,.successor 7)],0x10000002d59f1ff0100000026522d07810000001d807b0f010000001f4a6810010000001cdf377d410000001f4a68100100000017bb3d3b010000001842a318810000001842a31881000000113ade2101000000198d9d520100000013704e538100000013704e53810000000d52ff5501000000032b543201000000011861580100000032feb0bb810000002b3b94c801000000237878d481000000237878d4810000001bb55ce1010000001bb55ce10100000013f240ed810000001d174cca01000000163ea6cf81000000163ea6cf810000000f6600d501000000046c09068100000001b4b4e0010000001d77f20001000000168f307c810000000fa66ef90100000011fae29f810000000bfc97150100000001d4ebf201000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,7,31,2,143],⟨[0,1],[]⟩⟩,[(28905,.height 8),(6566,.nested 5 7),(42894,.nested 6 7),(21635,.successor 7)],0x10000002d4f96a1010000002647dca6010000001d6a1df6010000001f4022ab010000001cc7fe0e010000001f4022ab0100000017a6a3cb01000000183868b001000000183868b0010000001130aeb50100000019816d3401000000136484bf81000000136484bf810000000d479c4b0100000003213abf01000000010dcb620100000032a7fadb410000002aef27f641000000233655114100000023365511410000001b7d822c410000001b7d822c4100000013c4af47410000001cd8039e01000000160a023f81000000160a023f810000000f3c00e1010000000453097d41000000019ffe240100000016901e86010000000fa74ab30100000011fa06e5810000000bfc04990100000001d5a30d01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,7,31,2,151],⟨[0,1],[]⟩⟩,[(32062,.height 8),(8929,.nested 5 7),(40537,.nested 6 7),(18472,.successor 7)],0x10000002eab46328100000027a3ad2d010000001f98fc0781000000209c1427810000001f05ef6041000000209c14278100000019b77c508100000019947b220100000019947b2201000000128ce21c8100000018e3030101000000131abd6b41000000131abd6b410000000d5277d581000000047db0118100000001c1ecaa01000000397d7a4161000000310f9f5de100000028a1c47a6100000028a1c47a610000002033e996e10000002033e996e100000017c60eb3610000001fc3be13010000001895369f410000001895369f410000001166af2b8100000006ea58ec610000000309a044010000001739c724010000001050bc628100000010fd25f5410000000b536ea381000000027ea6df81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,7,31,2,159],⟨[0,1],[]⟩⟩,[(31582,.height 8),(8813,.nested 5 7),(40659,.nested 6 7),(18947,.successor 7)],0x10000002e85cb7881000000277e4c15810000001f53cba0810000002076ccb2810000001ebe794f010000002076ccb2810000001976f0e081000000196f4d4f81000000196f4d4f810000001267cdec8100000018d740c001000000130aeec9c1000000130aeec9c10000000d3e9cd3810000000458cf268100000001a5f8e701000000388c267861000000303967476100000027e6a8166100000027e6a816610000001f93e8e5610000001f93e8e561000000174129b4610000001f314213010000001819b04ec10000001819b04ec100000011021e8a81000000069bab526100000002d2fb02010000001048de39810000000b5c28868100000002765ad981000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,7,31,2,167],⟨[0,1],[]⟩⟩,[(35981,.height 8),(49470,.nested 6 7),(14549,.successor 7)],0x10000002d0b8da30100000026040a96810000001eff2bcf010000001efc878a010000001e7ed2c0c10000001efc878a0100000018f85adf0100000017f5047d8100000017f5047d8100000010ed8171010000001ebfe0320100000017b85d258100000017b85d258100000010b0da190100000002de7b580100000002a1d400010000003f05ae2b0100000035b75222810000002c68f61a010000002c68f61a01000000231a9a1181000000231a9a118100000019cc3e09010000002935bd5661000000208689048100000020868904810000001743e61541000000072f85f80100000004ca5950010000001ba4bd820100000014bb8e218100000014bb8e21810000000dd25ec101000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,31,2,175],⟨[0,1],[]⟩⟩,[(9096,.height 6),(53146,.height 8),(25172,.nested 6 7),(12586,.successor 7)],0x1000000488710f2010000003f762cff010000003a89ddd6010000003665490c010000003a2fd82e810000003665490c01000000322d0532010000002d546519010000002d54651901000000244381260100000030bac93a210000002749311d0100000027e3e983010000001e384ab9010000001221b940010000000d994af00100000042c23171b100000039b14d7eb100000030bac93a21000000305a1510010000002749311d0100000027e3e983010000001e384ab90100000027e3ec71010000001e384f9b010000001fbb1dd28100000016aa39df810000000d994af0010000000910dca0010000000d9960e9010000000910eb4601000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,2,183],⟨[0,1],[]⟩⟩,[(9469,.height 6),(53118,.height 8),(24942,.nested 6 7),(12471,.successor 7)],0x100000048aea257010000003f98cef6810000003ab803cd010000003682fb96010000003a5ed0b7c10000003682fb960100000032549697010000002d6d2835810000002d6d283581000000245754d50100000030d55026b100000027f9a2ca81000000275e93f7810000001e48c1cf81000000122bae14010000000da0c28f01000000430ecf31d100000039f8fbd15100000030d55026b1000000310f762b0100000027f9a2ca81000000275e93f7810000001e48c1cf8100000027f9a153810000001fcc63d1c10000001e48bf5e8100000016b69071410000000da0c28f010000000915d70a010000000da0b792810000000915cfb701000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,31,2,191],⟨[0,1],[]⟩⟩,[(9894,.height 6),(53085,.height 8),(24681,.nested 6 7),(12340,.successor 7)],0x100000048db616b010000003fbff453410000003aec430b8100000036a4873b810000003a93ff866100000036a4873b8100000032815cfe010000002d891a23c10000002d891a23c1000000246dad0c0100000031705fa6a1000000281251c2c1000000281251c2c10000001e5b725b410000001236d2dc810000000da91d3b010000004395d8e9210000003a7a647e61000000317077b761000000312ddaaf8100000028126644c100000028126644c10000001e5b83724100000028fb8be0610000001fe01775a10000001fe01775a100000016c4a30ae10000000da92be101000000091b729601000000091b763f81000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,31,2,223],⟨[0,1],[]⟩⟩,[(28387,.height 8),(7866,.nested 5 7),(41640,.nested 6 7),(22106,.successor 7)],0x10000002d7f8a05010000002678d40c810000001d7adf83010000001f721e14010000001cd6729dc10000001f721e140100000017bd035501000000186b681b81000000186b681b810000001164b2230100000018a1c7c90100000012b461320100000012b46132010000000cc6fa9b01000000035746320100000000ec2d6d0100000031b4abde810000002a167f7c01000000227853198100000022785319810000001ada26b7010000001ada26b701000000133bfa54810000001ac7276f0100000014424a6e0100000014424a6e010000000dbd6d6d01000000048086ff41000000016766d60100000002329ec301000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,7,31,2,255],⟨[0,1],[]⟩⟩,[(59873,.height 8),(26751,.nested 6 7),(13376,.successor 7)],0x10000004a6348910100000041744652c10000003c38dff88100000038854414810000003bd93416a1000000388544148100000033d272f0010000002f5f7f48410000002f5f7f484100000025319b20c100000030ee1e3fb100000027af66464100000027af6646410000001e20f4e82100000014c93b1b810000000f96ed3f0100000042b63c40f100000039c74155b100000030ee049d31000000309e4b388100000027af504d4100000027af504d410000001e20e298a100000028ee35e0010000001fff3af4c10000001fff3af4c100000017104009810000000f96de99010000000a64946601000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,31,3,2],⟨[0,1],[]⟩⟩,[(21917,.height 8),(25527,.vote 6 7),(6004,.vote 6 8),(13986,.vote 7 8),(5352,.wait 5 6 5),(11151,.nested 6 7),(14697,.nested 7 8),(1366,.slope 5 6)],0x100000019199e6991000000168d34971100000014e906734100000013608618f100000014e7502bc1000000138994ebc10000001217d2b7c1000000106c03cdc1000000106c03cdc10000000d56019ce10000000e86506d810000000c1a9686810000000c1a96868100000009aedc9f810000000811ad7e6100000004d768d1810000000db79ec8010000000bb244ea410000000c46705e8100000009f771f14100000009f771f14100000007b00271210000000811be91010000000674975ac10000000674975ac100000004d77024810000000408d49e81000000019d21b801000000103964f5910000000e7b8bff110000000c1d6e5cf10000000c467d2fc100000009f77cedc100000009f77cedc100000007b00b98e10000000811c98d810000000674a082810000000674a0828100000004d77777810000000408d93261000000019d25618100000007f515a8c10000000674a8178100000006a07a5a8100000005200cc94100000005200cc94100000003a72e2521000000033a596901000000026bc30ec1000000026bc30ec1000000019d2cb481000000019d21fa01000000000000000,0x1da000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,3,3],⟨[0,1],[]⟩⟩,[(21409,.height 8),(29633,.vote 6 7),(17101,.vote 7 8),(4901,.wait 5 6 5),(10907,.nested 6 7),(14363,.nested 7 8),(1685,.slope 5 6)],0x100000017a65219b100000015f68ca731000000145bc3da7100000012dc99a9410000001457980041000000130231ee010000001198b46d010000000ff61605e10000000ff61605e10000000ceaae91510000000e2ce83e810000000bd01299010000000bd012990100000009733cf38100000007dfe8f21100000004b991a8810000000b6e4cf281000000097361d3310000000a992d75d1000000089c806791000000089c806791000000069de4e661000000064d007781000000054019f741000000054019f74100000003f010452100000003efeafc7100000001932ce4010000000e16ac33310000000bc64fa7410000000bebe7ec0100000009a96275e100000009a96275e1000000076791735100000007e034ae81000000064cf57b01000000064cf57b0100000004b9b6478100000003eff8b811000000019337e08100000007c5e5cc2100000006430c15810000000668a45a4100000004efbad46100000004efbad461000000037785c21100000003268d0d01000000025ce9c9c1000000025ce9c9c10000000193468681000000019328b2c1000000000000000,0x2003b4000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,3,5],⟨[0,1],[]⟩⟩,[(17729,.height 8),(34297,.vote 6 7),(21146,.vote 7 8),(4470,.wait 5 6 5),(8552,.nested 6 7),(13141,.both 7 8),(665,.slope 5 6)],0x100000012c9cb415100000011275d8e61000000109c5882f10000000ef5dfe0e10000001064be31510000000ee0e615610000000e668fb9610000000cb47ec5a10000000cb47ec5a10000000a5df1be610000000b2c740ae1000000094fb342c1000000094fb342c10000000772f27aa1000000063513289100000003b970ea61000000090080d07100000007730689c1000000086192c77100000006d41880c100000006d41880c10000000566a5247100000004f75fa22100000004236f433100000004236f4331000000031a915da1000000031a844ac1000000013dcb6c210000000a675f6651000000095fcc7a5100000008d07c52d100000007bd51152100000007bd5115210000000605a9c3f10000000635465a6100000004f76b485100000004f76b485100000003b9903641000000031a969a41000000013dda122100000004f765d2810000000403c2dec10000000403c2dec100000002eb0896a1000000027bb8240100000001dcca1b0100000001dcca1b01000000013ddc1201000000013dd19c81000000000000000,0x3dd600000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,3,7],⟨[0,1],[]⟩⟩,[(17478,.height 8),(39214,.vote 6 7),(16905,.vote 7 8),(4724,.wait 5 6 5),(8417,.nested 6 7),(12947,.both 7 8),(315,.slope 5 6)],0x100000012965ea2c100000010f9bfaff100000010330c14c10000000ed041dc91000000102ef437d10000000ebe0c24a10000000e0f30a6410000000c9a78e7610000000c9a78e7610000000a53dc8ae10000000b073df9210000000930b482810000000930b48281000000075a2b0be100000006207a9a8100000003ad181ea100000008e0f118e1000000075a325411000000084417e62100000006bd59215100000006bd592151000000056d1fb39100000004e6cec7610000000415afc7110000000415afc7110000000310447b71000000031041f0d10000000139b796e1000000094c87b5a100000007b39a8be100000007b39a8be10000000609d9fad100000006205f9da100000004e6b1f27100000004e6b1f27100000003ad04474100000003102fa1510000000139a8f0e100000004e6c78d8100000004069fb94100000004069fb94100000002f9b3a0a1000000027364cb0100000001d68b984100000001d68b98410000000139b265810000000139b05d01000000000000000,0x40079db000000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,3,9],⟨[0,1],[]⟩⟩,[(16371,.height 8),(40768,.vote 6 7),(18145,.vote 7 8),(4528,.wait 5 6 5),(7879,.nested 6 7),(12125,.both 7 8),(184,.slope 5 6)],0x100000011529c92710000000fd015eb410000000f160ee4410000000d9c2e40110000000f7b51de510000000e083907810000000d6484c3e10000000bd4a5a6210000000b992764d100000009b55e73610000000a15c6fb71000000089c9aa98100000008699c286100000006e3b0362100000005bdba68310000000371db4f61000000092d0c5ef1000000079d0d9c8100000007bc2f1b710000000650a110e1000000067ba1f011000000051d8c147100000004d023a49100000003d3cb7bf100000003d1cb79b100000002ded96a0100000002ded8fb610000000125f3c52100000009bd8f04b100000008dd7010710000000839bbccd1000000073cd691a100000005b08941710000000497c577910000000371d4e6c100000002ded8fb610000000125f3c52100000004d89ade8100000003cafb424100000002d1a7d4a100000001b8e40ac10000000125ed5c810000000125ed0401000000000000000,0x3e76c0000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,31,3,11],⟨[0,1],[]⟩⟩,[(16156,.height 8),(41194,.vote 6 7),(18263,.vote 7 8),(4511,.wait 5 6 5),(7774,.nested 6 7),(11965,.both 7 8),(137,.slope 5 6)],0x1000000111a8422f10000000f9d0dcc010000000edea2d0310000000d708f9c310000000f0ad92bd10000000ddb8261410000000d07a8aa010000000baf768dc10000000b74c1467100000009984f02d100000009f42e9771000000087fe96c41000000084d972f2100000006ccbd74a100000005aab619010000000366658561000000090e4410d10000000783bc8da100000007a23603b1000000063b9e4231000000066886eac1000000050fc6d51100000004c012f65100000003c7028f3100000003c50c6d1100000002d5439e2100000002d5617f31000000012221d72100000008c1ea19310000000726ef314100000005a0d891e1000000048872fb51000000036657ef4100000002d5617f31000000012221d72100000004ca73a84100000003c089abe100000002cb83f81100000001b31e6181000000012214410100000001222c2841000000000000000,0x3e7b6000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,31,3,13],⟨[0,1],[]⟩⟩,[(15725,.height 8),(41743,.vote 6 7),(18812,.vote 7 8),(4507,.wait 5 6 5),(7562,.nested 6 7),(11643,.both 7 8),(7,.slope 5 6)],0x100000010a53c1bd10000000f31e8fb410000000e860441610000000d1af7cc910000000eab3ea6310000000d52f6bd610000000ce6c9de610000000b671353810000000b2df283510000000960ef691100000009b1928fc10000000846fa32c1000000081602a4e1000000069f2c646100000005848fb011000000034f90c7a100000008da044ad10000000751a14ba10000000770ad3bd1000000061207bbe1000000064473868100000004f6e928b100000004a084583100000003ade1725100000003ac0011a100000002c267bb1100000002c247cee1000000011a8a79e100000007ef5ab9f100000006fce96c0100000005840abe81000000046a158831000000034f8cf6c100000002c2357f61000000011a7bd3e100000003ad75f06100000002c1d52cd100000001a7dff681000000011a954f01000000011a7bc541000000000000000,0x7cf6c000000000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,3,15],⟨[0,1],[]⟩⟩,[(15508,.height 8),(43271,.vote 6 7),(17816,.vote 7 8),(4354,.wait 5 6 5),(7461,.nested 6 7),(11485,.both 7 8),(105,.slope 5 6)],0x100000010659e35e10000000ef77272310000000e4745f2410000000ce7de19910000000e65d0f0610000000d1e6748e10000000c835ed8410000000b39090ce10000000b00aeb3910000000937e98281000000098e4f19710000000828e7ab0100000007f89a39e100000006871f6f210000000570978f1100000003438ef76100000008ba2184b10000000736c6a0410000000755e0a9b100000005fbc9ce410000000628413f6100000004ddc5c8b1000000048f73ca1100000003a0587071000000039e758e7100000002b842244100000002b844fbc10000000116801b2100000006df08a0610000000569292391000000045a274c1100000003439f1dc100000002b8574b4100000001168ec121000000039b5c5d0100000002b0c440c100000001a1c269410000000116819b81000000011683e181000000000000000,0x7cf76000000000000000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,31,3,23],⟨[0,1],[]⟩⟩,[(14112,.height 8),(477,.vote 5 6),(46333,.vote 6 7),(17793,.vote 7 8),(4051,.wait 5 6 5),(6786,.nested 6 7),(10449,.both 7 8)],0x10000000ef39924210000000da65c50710000000d061c57510000000bcd599c310000000d0fc040610000000be5c4b2e10000000b58bf9a410000000a1661dc310000000a49a6e2c1000000087fa0e51100000008b30550510000000741ad4ba1000000076d9f514100000005f14acb2100000004f3b7eb2100000002f8a1bee100000007e1fe39010000000691610221000000070027fda100000005af8ac6c10000000572937311000000048975a9510000000426eca991000000034b822071000000034d32e1f10000000279e53fc10000000279dbcc1100000000fd8b3fa1000000065379e441000000050839866100000003f637f29100000002f8a90c410000000279dbcc1100000000fd8b3fa1000000035ad82561000000028e5d6751000000017c5bd38100000000fd928d0100000000fd8afd41000000000000000,0x3f3dd800100000000000100000008000000000004000000000000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,7,7,31,3,31],⟨[0,1],[]⟩⟩,[(13227,.height 8),(868,.vote 5 6),(47670,.vote 6 7),(19555,.vote 7 8),(3669,.both 5 6),(5871,.nested 6 7),(9139,.both 7 8)],0x10000000e2f7b94e10000000cf2440f910000000c67269ad10000000b34b99db10000000c7d8dd5b10000000b5ef146410000000ae4856ee100000009af050ba100000009af050ba100000008458d7c310000000857bda7e1000000070912da31000000070912da3100000005d556fb0100000004dc639df100000003022382a100000007d63d0b21000000068bb8814100000006ab982a41000000056c634811000000056c6348110000000461f66071000000040f2df56100000003313a802100000003313a8021000000026e35f961000000026e283dc100000001105a68e1000000048c510d2100000002a447c06100000002338197c100000000e16eb0e10000000258bc52f100000000e16a5ea100000000e15f6221000000000000000,0x7cf3b000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,3,39],⟨[0,1],[]⟩⟩,[(13042,.height 8),(7335,.vote 5 6),(49888,.vote 6 7),(17250,.vote 7 8),(217,.successor 5),(3963,.nested 6 7),(8306,.both 7 8)],0x10000000f228a2cd10000000ddb378db10000000d73195f810000000c35c5ff810000000d7fe6eab10000000c4f7c37010000000bf3dc89410000000ab2bf45210000000ab2bf452100000009585fcc910000000a1f4837c1000000087113e741000000087113e74100000006c2df96c100000003e505d6e1000000036676f5c1000000069d4828a1000000058e43aa61000000060f8dcf61000000050089512100000005008951210000000472cef7e10000000477e11ec100000003bfefd22100000003bfefd22100000002d135a83100000001ae2b39a1000000012583074100000005893c1ac1000000046dc94de1000000046dc94de10000000352568101000000011b70e7410000000236e9650100000001a92f0bc100000001a92f0bc1000000011b74b281000000000000000,0x1f7b4f00000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,31,3,47],⟨[0,1],[]⟩⟩,[(12499,.height 8),(8195,.vote 5 6),(49201,.vote 6 7),(18540,.vote 7 8),(3735,.nested 6 7),(7829,.both 7 8)],0x10000000eae6df4010000000d74021e510000000d11e05b210000000bd647e2310000000d2a98d8410000000c05c3cc410000000baf68a5a10000000a74fccff10000000a6f7ff341000000093af25cb100000009bf4872b100000008473357810000000826462b6100000006a5f5c52100000003b7b2f83100000003637aa06100000006d91aaa1100000005cdeb9dd100000005cdeb9dd100000004c2bc9191000000053b573ef1000000043d299f5100000004b53c3c1100000003abfd887100000003bfd68bf100000002c51e15c100000001a14ae411000000012c256021000000042cb08711000000032185a4c1000000010b2fe0210000000190b8d6c1000000010b25e481000000000000000,0x3eed3c0000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,31,3,55],⟨[0,1],[]⟩⟩,[(12227,.height 8),(8015,.vote 5 6),(49937,.vote 6 7),(18508,.vote 7 8),(3654,.nested 6 7),(7659,.both 7 8)],0x10000000e5b1da4e10000000d278a2a510000000cc78979810000000b9447cee10000000cdbce2e410000000bbd5992f10000000b68de16110000000a354a9b810000000a3aa8f6d100000009076cb5210000000988f6024100000007f8d981e100000008190fa5c10000000680e59c6100000003a2f15bd100000003509189a100000006b2fb2df100000005ad9cc7710000000623875c51000000051e28f5d100000004a83e60f10000000425910271000000049b028e3100000003aaf301a100000003978aa85100000002b5afad1100000001982e29f100000001259833e100000004157af03100000003101d00c100000001056121e10000000188081b8100000001055abd01000000000000000,0x1f769e0000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,3,63],⟨[0,1],[]⟩⟩,[(11779,.height 8),(7471,.vote 5 6),(51654,.vote 6 7),(18198,.vote 7 8),(3520,.nested 6 7),(7378,.both 7 8)],0x10000000dcbcb2fe10000000ca37c53810000000c470112710000000b1e6f13110000000c5c0ca8b10000000b48165aa10000000af6b4216100000009ce65450100000009ce65450100000008a802be710000000927c826e100000007ae17114100000007ae1711410000000643e9c8410000000380de80e100000003318003c100000006cc1cde5100000005c8ae4ce100000005e5aff3e100000004e9e380e100000004e9e380e100000003feae45a100000004845db87100000003889145710000000388914571000000029c489f1100000001894175a1000000011adb5f4100000002f357aa8100000000fbc9454100000000fbc52001000000000000000,0x7dee9e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,31,3,95],⟨[0,1],[]⟩⟩,[(10699,.height 8),(54928,.vote 6 7),(26628,.vote 7 8),(3500,.wait 5 6 5),(389,.nested 6 7),(3856,.wait 7 8 7)],0x10000000c2fb98e210000000b0ac122e10000000aece998c100000009c69509d10000000b1026c6e100000009f1bf0e8100000009d77c430100000008bbe8624100000008bbe8624100000007b86b2d21000000075694ad01000000067b7c3a41000000067b7c3a4100000005a063c78100000005f691dec100000003ea32e20100000004f87851c100000004302bd481000000048aea0e0100000003c29d90c100000003c29d90c1000000034d416041000000027a00b001000000020c726c41000000020c726c41000000019ee4288100000002fb4556c100000001878f42010000000223abb9c100000000db145e0100000000db0e9d01000000000000000,0x5cd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,3,127],⟨[0,1],[]⟩⟩,[(10198,.height 8),(5780,.vote 5 6),(57618,.vote 6 7),(21534,.vote 7 8),(4871,.wait 7 8 7)],0x10000000c55859b510000000b3ed3a8710000000b211e20410000000a02b66ee10000000b3c36a9310000000a2c0dede10000000a11e90fa100000008fb371cc100000008fb371cc1000000081d0f49a10000000855d920c10000000725024fa10000000725024fa100000005f42b7e81000000042ae5f94100000003927ddc4100000004b225b071000000040e772b01000000042ad8cb01000000039270ae01000000039270ae0100000002fa08910100000002fa0891010000000261a074010000000261a0740100000001c938570100000001c93857010000000130d03a010000000130dd6841000000000000000,0x3dd8f00000000000001000000001000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,3,131],⟨[0,1],[]⟩⟩,[(29582,.height 8),(6639,.nested 5 7),(42863,.nested 6 7),(20916,.successor 7)],0x100000025fcc63c810000002666e76d010000001db874e4810000001f601428810000001d19b5dac10000001f6014288100000017ef1fb381000000185940e401000000185940e40100000011526d9f810000001996832701000000137d1dbec1000000137d1dbec10000000d63b856810000000344c716810000000130ed86010000002c28bdfa21000000244679f3a1000000244679f3a10000001c6435ed210000001c6435ed210000001481f1e6a10000001dc338050100000016ce61dac100000016ce61dac10000000fd98bb08100000004bd69d9a100000001efdf5c01000000246e8173010000001d842d1a810000001d842d1a810000001699d8c2010000001699d8c2010000000faf84698100000017f399f10100000011f6b374c100000011f6b374c10000000bf9ccf88100000001dadbb881000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,7,31,3,135],⟨[0,1],[]⟩⟩,[(29304,.height 8),(6649,.nested 5 7),(42857,.nested 6 7),(21190,.successor 7)],0x100000025dc87d78100000026567b53010000001d95ad15810000001f4fbe07810000001cf59e5a410000001f4fbe078100000017cf0d4081000000184900bc01000000184900bc01000000114243708100000019847ce501000000136b890341000000136b8903410000000d529521810000000334c8d9810000000120ad5e010000002bb3e7b2e100000023e14a056100000023e14a05610000001c0eac57e10000001c0eac57e1000000143c0eaa610000001d639a7b01000000167ec63741000000167ec637410000000f99f1f3810000000496d34f6100000001d0496c010000001d8576b181000000169afdba01000000169afdba010000000fb084c28100000017f2be370100000011f60ea94100000011f60ea9410000000bf95f1b8100000001db92d381000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,7,31,3,139],⟨[0,1],[]⟩⟩,[(28756,.height 8),(6536,.nested 5 7),(42980,.nested 6 7),(21729,.successor 7)],0x1000000259312e901000000262c3221010000001d473dbd010000001f25a471010000001ca499ff010000001f25a471010000001785f78901000000181f16c101000000181f16c10100000011188911010000001973b8e7010000001356ea15010000001356ea15010000000d3a1b4301000000030b6db10100000001007d9f010000002ac2586781000000230e789981000000230e7899810000001b5a98cb810000001b5a98cb8100000013a6b8fd810000001cba9a520100000015f079620100000015f07962010000000f26587201000000043ef9618100000001921692010000001d7ecfd0010000001693fb4b010000000fa926c601000000120340f5010000000c022b4e0100000001d37dbc01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,7,31,3,143],⟨[0,1],[]⟩⟩,[(28603,.height 8),(6544,.nested 5 7),(42974,.nested 6 7),(21879,.successor 7)],0x100000025815d380100000026232b56810000001d342aed010000001f1caff6010000001c90cf77c10000001f1caff601000000177466770100000018163495810000001816349581000000110fb935010000001969563601000000134ce2f181000000134ce2f1810000000d306fad010000000302c2740100000000f78924010000002a8266c68100000022d71fe60100000022d71fe6010000001b2bd905810000001b2bd9058100000013809225010000001c85bb2a0100000015c47c658100000015c47c65810000000f033da101000000042a0464010000000180c018010000001694c4b5810000000fa9dde10100000012029c29810000000c01bd710100000001d4103801000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,7,31,3,151],⟨[0,1],[]⟩⟩,[(31757,.height 8),(8903,.nested 5 7),(40620,.nested 6 7),(18720,.successor 7)],0x100000027919bee81000000277ed569c10000001f62a2748100000020787580810000001ece55ac2100000020787580810000001984dc1c0100000019721597410000001972159741000000126bb5ae0100000018cb7e7f01000000130383fc01000000130383fc010000000d3b897901000000045ef5db8100000001ab94730100000030a0d454610000002840c1e2210000002840c1e2210000001fe0af6fe10000001fe0af6fe100000017809cfda10000001f70afde01000000184f02d201000000184f02d201000000112d55c60100000006c078192100000002e9fbae01000000173e089e410000001052f4030100000011060d9f010000000b595e6a01000000027ccacc81000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,7,31,3,159],⟨[0,1],[]⟩⟩,[(31313,.height 8),(8792,.nested 5 7),(40736,.nested 6 7),(19159,.successor 7)],0x100000027556d7001000000275bf35c010000001f225c99010000002055aeea010000001e8bf666810000002055aeea010000001948e48c01000000194f6a7801000000194f6a7801000000124926060100000018c11bce0100000012f544860100000012f54486010000000d296d3e01000000043c9d22010000000191beae010000002fda53fc010000002793570c010000002793570c010000001f4c5a1c010000001f4c5a1c0100000017055d2c010000001ee9b4340100000017dd246e0100000017dd246e0100000010d094a8010000000677634c0100000002b7751c01000000104b5f18010000000b61aa70010000000274da5401000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,7,31,3,167],⟨[0,1],[]⟩⟩,[(35664,.height 8),(49527,.nested 6 7),(14810,.successor 7)],0x100000026d2fe530100000025e099b6410000001ec95af4010000001eda4873010000001e47b1e6210000001eda48730100000018c65bcc8100000017d3f72fc100000017d3f72fc100000010cda5ec810000001ea4186101000000179dc71dc1000000179dc71dc1000000109775da8100000002c1036601000000028ad35401000000353d3833410000002bfd5bb7010000002bfd5bb70100000022bd7f3ac100000022bd7f3ac1000000197da2be8100000029058b3bb1000000205c664641000000205c664641000000171fa736a100000006fde9c60100000004a94684010000001bace4e90100000014c1abaec100000014c1abaec10000000dd6727481000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,3,175],⟨[0,1],[]⟩⟩,[(6804,.height 6),(53323,.height 8),(26582,.nested 6 7),(13291,.successor 7)],0x100000043205574010000003ea2797081000000396f91c50100000035afd6da0100000039108138c100000035afd6da01000000313b1047010000002cbd3443810000002cbd34438100000023ca91ad01000000301829e8f100000026c615e181000000275ecc1e810000001dd374838100000011e54c80010000000d6bf9600100000038f0c4d501000000301829e8f10000002fb8b8780100000026c615e181000000275ecc1e810000001dd3748381000000275ecaa7810000001dd37212810000001f51390ec1000000165e9678410000000d6bf9600100000008f2a640010000000d6bee638100000008f29eed01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,31,3,183],⟨[0,1],[]⟩⟩,[(7184,.height 6),(53294,.height 8),(26348,.nested 6 7),(13174,.successor 7)],0x1000000435292c8010000003ec5a69101000000399e762a0100000035cdfe940100000039403bd98100000035cdfe9401000000316342ce010000002cd65697010000002cd656970100000023deae9a01000000303326efe10000002774e49d0100000026dbd7f3010000001de432670100000011ef5ea0010000000d7386f8010000003938796ab1000000303326efe1000000306c8c9a010000002774e49d0100000026dbd7f3010000001de43267010000002774e1af010000001f62cbf5810000001de42d8501000000166b23f8810000000d7386f80100000008f7af50010000000d7370ff0100000008f7a0aa01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,31,3,191],⟨[0,1],[]⟩⟩,[(7622,.height 6),(53260,.height 8),(26079,.nested 6 7),(13039,.successor 7)],0x1000000438c4411810000003eedff8bc100000039d44f908100000035f091e58100000039770c232100000035f091e581000000319168c5010000002cf3243f410000002cf3243f4100000023f5b6990100000030cd87c471000000278e54f141000000278e54f1410000001df7756ec100000011fadb4c810000000d7c238f0100000039b9c6f64100000030cd9fd521000000308bde6c81000000278e697341000000278e6973410000001df78685c100000028748e61a10000001f771968610000001f771968610000001679a46f210000000d7c32350100000008fd76ce0100000008fd732481000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,31,3,223],⟨[0,1],[]⟩⟩,[(28148,.height 8),(7837,.nested 5 7),(41725,.nested 6 7),(22289,.successor 7)],0x1000000259cfcc0810000002657dae3010000001d4cbfa6810000001f525888810000001ca76246c10000001f525888810000001791f80b81000000184cd62e01000000184cd62e01000000114753d381000000188ea3e20100000012a167684100000012a16768410000000cb42aee81000000033c4f1e8100000000d9b1fb0100000029d4f587c10000002240db45410000002240db45410000001aacc102c10000001aacc102c10000001318a6c0410000001a96f22001000000141b1dbe41000000141b1dbe410000000d9f495c81000000045fc03061000000014f41320100000002308bc181000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,7,31,3,255],⟨[0,1],[]⟩⟩,[(57975,.height 8),(28017,.nested 6 7),(14008,.successor 7)],0x100000043ec4825810000003fcac4e1410000003a500ccf8100000036f6ecfb8100000039ebdb176100000036f6ecfb810000003244985a010000002e231515c10000002e231515c1000000244f578b410000003012ac935100000026eb51bdc100000026eb51bdc10000001d7077a1e100000013a78d64810000000ebda9210100000038cfdfcfc10000003012c635d10000002fbf46ef8100000026eb67b6c100000026eb67b6c10000001d7089f161000000283964d0010000001f658597410000001f658597410000001691a65e810000000ebdb7c70100000009d3cfda01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,31,5],⟨[0,1],[]⟩⟩,[(8444,.height 7),(40015,.vote 1 2),(4741,.vote 5 6),(46660,.vote 6 7),(52,.wait 5 6 5),(88,.nested 6 7)],0x100000008e866ba0100000007f6d1060100000007f83f3c0100000006fcc729010000000900fec601000000071dd35e01000000071f15a201000000062d028581000000062d0285810000000560462a0100000005a10a400100000004b050460100000004b050460100000003bf964c0100000001e4a4ae0100000001de225801000000001037ef81000000000d35ff01000000000e8f2181000000000b8d3101000000000b8d31010000000009e463010000000006a338010000000004fa6a010000000004fa6a010000000003519c010000000003412b01000000000000000,0xfc00f1e0783e6e078420f02c210fc078f07c1f007c1b0843e0d8c20fc01e1e0f81f1307c0cc30c0fc038f0781e078001e0007e03c781e0781e12a1f049082,10⟩,
  ⟨⟨[0,0,1,1,7,7,31,7],⟨[0,1],[2]⟩⟩,[(43011,.vote 1 2),(23788,.vote 6 7),(4579,.wait 5 6 5),(10216,.nested 6 7),(16815,.late 2 8),(1592,.slope 5 6)],0x10000000e6c3541310000000c8b2084310000000b656998710000000b066670f10000000d5715d3a10000000a97645c410000000994ec59a1000000090bab80e1000000090bab80e100000006ee3a7511000000075ffd320100000005e664280100000005e6642801000000046ccb1e0100000003b01a40110000000179990a0100000005dccecdf1000000049ee062e1000000049ee062e1000000033e3bdc1100000002f33214010000000236658f010000000236658f010000000179990a010000000179af2941000000000000000,0x1800400000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,7],⟨[0,1,2],[3]⟩⟩,[(51516,.vote 1 2),(20280,.vote 6 7),(3832,.wait 5 6 5),(8678,.nested 6 7),(14282,.late 3 8),(1412,.slope 5 6)],0x10000000aa496fe7100000009ab1ec811000000095a701a610000000b5162c44100000008fbb24a01000000082029c84100000007ab70518100000007ab70518100000005de3f58c1000000064342920100000005029c638100000005029c638100000003c1f6350100000003219e62810000000140a9d80100000004f81da66100000003e972c98100000003e972c98100000002bc96bcc10000000281450a0100000001e0f3c78100000001e0f3c7810000000140a285010000000140a1aa01000000000000000,0x1800000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,7],⟨[0,1,2,3],[]⟩⟩,[(4708,.height 7),(79813,.vote 1 2),(1664,.vote 2 3),(333,.vote 4 5),(8934,.vote 6 7),(1700,.wait 5 6 5),(2848,.nested 6 7)],0x100000003a2e0bfe100000003363175210000000426b2320100000003194d5a0100000003194d5a0100000002ab89b18100000002a202ba8100000002141c94c1000000021426780100000001a9b8600100000001a9b86001000000013f4a4801000000010a0958c1000000006a6e180100000001c1b02121000000016c3f69810000000162b87281000000010a0958c100000000d4dc3001000000009fa52401000000009fa52401000000006a6e1801000000006a662f01000000000000000,0x20060060838307081c000,11⟩,
  ⟨⟨[0,0,1,1,7,7,31,9],⟨[0,1],[2]⟩⟩,[(32070,.vote 1 2),(38529,.vote 2 3),(5731,.vote 4 5),(7967,.vote 6 7),(2127,.wait 5 6 5),(4757,.nested 6 7),(8073,.late 2 8),(746,.slope 5 6)],0x100000007b1f7e48100000006caff798100000005a392f2e10000000543fa14f10000000723851d31000000058d9f5a110000000511879fb1000000048a55e171000000041060f261000000035c9427310000000343df75a100000002e2230341000000029e165bc1000000022b56bf8100000001c8f128d100000000bdbe380100000003d128cea100000002f9014381000000027ce98921000000025496e6e10000000182389b310000000107c7774100000000afda4f8100000000afcf8241000000000000000,0x300402006080081004000030040800000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,9],⟨[0,1,2],[3]⟩⟩,[(36691,.vote 1 2),(42361,.vote 2 3),(4084,.vote 6 7),(193,.wait 5 6 5),(5189,.nested 6 7),(8441,.late 3 8),(3041,.slope 5 6)],0x100000005ee5f0af10000000489ec1011000000041dee40d100000005c0101c410000000479ae6c7100000003f7ee9811000000036395f19100000003195b4211000000024c7446f10000000345a58fa100000002e8585e41000000029e1daec1000000022e41d18100000001d135b0b100000000ba14b80100000002dfcb20a100000001ee658781000000016ca5b32100000001355768a1000000007b401a01000000011724924100000000ba18618100000000ba163bc1000000000000000,0xc0101003000008002000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,9],⟨[0,1,2,3],[]⟩⟩,[(5575,.height 7),(67837,.vote 1 2),(19398,.vote 2 3),(1621,.vote 6 7),(6,.successor 4),(169,.both 5 6),(3425,.nested 6 7),(1969,.slope 5 6)],0x10000000369bb0b1100000002bea0177100000003e0c558d100000002f78cf1f100000002f78cf1f1000000024383a3410000000211d521c1000000018affeb810000000229a1777100000001ec0b2b9100000001ba5caa1100000001710d9c2100000001339711c1000000007b06240100000002415f2f11000000014c658f91000000014c658f9100000000d26fac2100000000576f066100000000b87bd191000000007b015421000000007b0c50a1000000000000000,0x1a02000400,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,11],⟨[0,1],[2]⟩⟩,[(32250,.vote 1 2),(38745,.vote 2 3),(4093,.vote 4 5),(12798,.vote 6 7),(1663,.wait 5 6 5),(2786,.nested 6 7),(7664,.late 2 8)],0x100000007e3677681000000070822a68100000005cb05cba1000000057bd2c49100000006e572661100000005a4b7101100000005070e231100000004b9fb6eb10000000471ddb66100000003be0c6d1100000003e3c59a410000000355f8f181000000032e1e4e8100000002965afd0100000001df0189d100000001171f140100000001ff8cb88100000001a060a12100000001043ebb11000000009c2b3f8100000000681cd5010000000068155a41000000000000000,0x60040c006040081030081006002060001000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,11],⟨[0,1,2],[3]⟩⟩,[(34732,.vote 1 2),(42982,.vote 2 3),(1277,.vote 4 5),(9182,.vote 6 7),(413,.wait 5 6 5),(3024,.nested 6 7),(6932,.late 3 8),(1457,.slope 5 6)],0x1000000058fa3b4710000000459f12e81000000040dcd4a710000000563c1bc310000000441a897b100000003abd88c310000000366cfbc11000000033b8d84110000000289bf67b100000003435c8a0100000002d2fb020100000002a7b8ca01000000022c86b40100000001a00badf100000000df9e1801000000014f98c68100000000e48ef6e100000000774dae8100000000a3efc601000000006d4a8401000000006d380cc1000000000000000,0x308181808081808020818018180000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,11],⟨[0,1,2,3],[]⟩⟩,[(2870,.height 7),(74021,.vote 1 2),(16090,.vote 2 3),(502,.vote 4 5),(3652,.vote 6 7),(6,.successor 4),(168,.both 5 6),(1761,.nested 6 7),(930,.slope 5 6)],0x100000001ca8c27810000000176fac3610000000239d02c410000000195972841000000017c662ec10000000137688c01000000011d87ca8100000000d82fb741000000011daa4ba100000000fddc82c100000000e3fbc14100000000be681c81000000009ebd79c1000000003f751e0100000000b7784f810000000079044241000000003985fc81000000005f37b7c1000000003f7de081000000003f88dd01000000000000000,0x20ef0010000e04400104000c0080800,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,13,2],⟨[0,1],[]⟩⟩,[(11153,.height 8),(1835,.vote 5 6),(30545,.vote 6 7),(45666,.vote 7 8),(2056,.wait 5 6 5),(3443,.nested 6 7),(5302,.both 7 8)],0x10000000c7d578ab10000000b331a4dd10000000b2385365100000009dc74f7d10000000b58ea43810000000a18a951410000000a49e9f5c100000008f7b71f8100000008a43d2de100000007b3e285a100000007be3136f100000006e4706441000000069ce34c0100000005b13f334100000004be6dbf11000000034adcd14100000004f2ef439100000003e112603100000003a0c35cf100000002a6a38601000000025f241b51000000025f384cb100000001651875c1000000048e17e6f100000003f666e4f100000003643a61f100000003d1bb3f61000000036355488100000002f578b1e100000002d20ce9810000000229cf5ff100000002029ac82100000001bb0dafe10000000181f5d2010000000141b098b10000000080abe5c100000001c2393e410000000181ea3b0100000000c0ed09c100000000809e06810000000080ae2e01000000000000000,0x40eedcb002000020000000000000000200000000000160000000002c0000000000000000000160000000000000000000000580000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,31,13,3],⟨[0,1],[]⟩⟩,[(7608,.height 8),(40914,.vote 1 2),(16865,.vote 6 7),(24688,.vote 7 8),(70,.successor 4),(1915,.both 5 6),(3120,.nested 6 7),(4821,.both 7 8)],0x100000008049d2551000000073515c7610000000726e542e10000000649d7bf41000000082886f801000000067531a80100000006a1d3700100000005b7df7cf10000000562cd282100000004c1380a7100000004c7e140a1000000044b8b74b10000000402a05091000000037c18068100000002e76bd9d100000001dd1b1e610000000383a8f67100000002d482cc71000000026e8458d100000001d9bda2110000000173b9ab810000000173b9ab8100000000b3bfc621000000039cb3ee110000000318cd7801000000034c52ac7100000002e8e064710000000293ce0fa1000000024c18d50100000001f8e2282100000001d66c3f41000000018d811b210000000160d8b42100000001260c6a8100000000759b922100000001880dae11000000012613e7b100000000b06751f10000000075a18fe10000000075a18fe1000000000000000,0x76b300000000000008000000000000000000006ba0000000000000005000000005000000000076dac0200008000c000a0000324000000000334000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,31,13,5],⟨[0,1],[]⟩⟩,[(14123,.height 8),(19433,.vote 1 2),(19693,.vote 6 7),(16273,.vote 7 8),(9473,.both 1 2),(3305,.wait 5 6 5),(7192,.nested 6 7),(9473,.nested 7 8),(1035,.slope 5 6)],0x10000000b4cc83af10000000adbaa36c10000001068ee42010000000be11a91d10000000d218e106100000009a9bfc7210000000ed43e20a10000000a8bf662210000000a13eed821000000088b80c67100000008d9f1c98100000007cb74cac1000000076492e6c1000000063c5d6f010000000532529a91000000031e2eb7810000000981bda3b100000005b268481100000004634f56210000000376eac80100000002993016010000000299304031000000010a133c010000000af8befd410000000733c403d10000000a26e792a10000000663a9722100000005eba1e82100000004e83d747100000004b1a4d98100000004283178c100000003c14f94c1000000031e23bb010000000299228491000000010a083f810000000683cab461000000034590b3a1000000024f28d5b1000000018f1cda01000000010a133c01000000010a135dc1000000000000000,0x734000000000040000000200000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,13,7],⟨[0,1],[]⟩⟩,[(8697,.height 8),(43117,.vote 1 2),(16873,.vote 6 7),(19869,.vote 7 8),(2178,.wait 5 6 5),(3648,.nested 6 7),(5618,.both 7 8)],0x100000009119eb1910000000818cbf69100000008232284010000000725a8399100000009318dc801000000073fe85201000000078bb85f41000000067ea6440100000006263389e10000000564fb5fe1000000056a20403100000004dca95e810000000490d9514100000003f06e6c4100000003485bd0110000000217f887c10000000405f2f611000000033d0de77100000002c4a31221000000021c8ea94100000001a422be1100000001a4282b7100000000c7cf374100000003980aeeb1000000035f6967010000000306f6ace100000002a9a61e81000000024ae363310000000221541d2100000001d5840fe1000000019900c6810000000154d5c5f100000000885a194100000001c65b1b410000000154c4df6100000000cc72de0100000000884c9401000000008850eb81000000000000000,0x754c0000000000000000000000d500000000000000000000000fb4c020000020010001c00000000ca0000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,13,9],⟨[0,1],[]⟩⟩,[(11263,.height 8),(43298,.vote 1 2),(14468,.vote 6 7),(12364,.vote 7 8),(1817,.both 1 2),(2358,.wait 5 6 5),(5748,.nested 6 7),(7560,.nested 7 8),(1124,.slope 5 6)],0x10000000ad417cb8100000009c9a95ed10000000ac12b2fd100000008cf181fc10000000c4032256100000009404aaa210000000a6274e4210000000857c002c10000000779a619c100000006b88485a10000000684d957810000000635031c010000000576a3c20100000004f735b001000000042360d021000000027b9ad80100000006027d5571000000047b1dd9e100000003691d25c100000002c24a8c010000000211b7e9010000000211bb36a100000000d3e32a0100000007b2d0be610000000586cc6d2100000006a8f6a7210000000508335ac100000003d2e972a1000000034f680901000000027b8c32010000000211a8e72100000000d3d4840100000003c38ed921000000028cb5cec100000001c15628a1000000013dd4bf0100000000d3e32a0100000000d3e5ce81000000000000000,0x39a000000000000194000000000003d4000000040002000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,13,11],⟨[0,1],[]⟩⟩,[(7267,.height 8),(29089,.vote 1 2),(41186,.vote 2 3),(5469,.vote 6 7),(5805,.vote 7 8),(27,.successor 4),(748,.both 5 6),(3547,.nested 6 7),(5407,.both 7 8),(1455,.slope 5 6)],0x1000000075389c7910000000683a0ae91000000062780ce310000000546327af10000000710e53521000000057113032100000005a3d083a100000004bce1172100000004599191e100000003ba8a7a8100000004118cf6d100000003c8d57fc1000000036585fa81000000030718cfe10000000285e44b41000000018382c9210000000308755ca100000002621bbc5100000001b5e2f8b100000001aea3e0d100000001430509f10000000142f74e5100000000812b9861000000032bced57100000002b832b5a100000001f671e5310000000204bcea7100000001839606c10000000142f74e5100000000812b98610000000134addc4100000000b382d80100000000c1cfed8100000000813ed601000000008133d981000000000000000,0xea3071083000c00000006104000000000039a307000c00600000002000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,13,13],⟨[0,1],[]⟩⟩,[(10928,.height 8),(45828,.vote 1 2),(14960,.vote 6 7),(11579,.vote 7 8),(556,.both 1 2),(3303,.wait 5 6 5),(5532,.nested 6 7),(7315,.nested 7 8)],0x10000000b173bcdb100000009efa851710000000a338fa80100000008c21b91510000000b845bb401000000090e6055010000000a05c883810000000857f3efe100000007818ba1a100000006dd017b91000000065e961d61000000060e44494100000005567d2ac100000004d8398f01000000040995dd71000000026c241a810000000597a650410000000470df35d100000003a237b96100000002b10529010000000204c5b3810000000204d4bdd100000000cebcce01000000066376e481000000051d00b7e100000004096caa91000000033aaf7841000000026c0325010000000204bdda7100000000ceaa7e8100000003902229c100000002b1013c610000000204c26e510000000136053c0100000000ceae280100000000ceba3041000000000000000,0xea00000000001800000000000ed000000010000200000,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,13,15],⟨[0,1],[]⟩⟩,[(7584,.height 8),(36463,.vote 1 2),(11174,.vote 2 3),(19080,.vote 6 7),(16335,.vote 7 8),(66,.successor 4),(1806,.both 5 6),(2943,.nested 6 7),(4548,.both 7 8)],0x100000008317642e100000007587b62e1000000072698aa21000000063bf7ff31000000081f2f8741000000066d39c74100000006aa74044100000005c21bf861000000055b8cbda100000004cdc79a8100000004c7db2381000000045ecff8210000000406e77ca1000000038f7537c100000002f77fea5100000001f0aa018100000003796bcb1100000002c88f7171000000026e2504c100000001d635e121000000017bc8c631000000017bbb0a9100000000c0d94e8100000002beb6be61000000022acf07c100000001bbd76561000000014ce94c41000000011560a611000000006ef764810000000171d090e10000000115648c8100000000a66cea21000000006efa8341000000006eef86c1000000000000000,0x79962060002000000000200000000732c0200080000002000000010000001e7ac40c001000002003800000000e68000000000000000000073400000000008000010000002,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,13,23],⟨[0,1],[]⟩⟩,[(6808,.height 8),(36148,.vote 1 2),(2378,.vote 5 6),(26766,.vote 6 7),(23648,.vote 7 8),(835,.both 5 6),(1336,.nested 6 7),(2080,.both 7 8)],0x100000007f5f8e4d10000000733319cd10000000736fe299100000006683d6951000000081074b221000000068ae6222100000006a6c22a2100000005d7ce5f9100000005c1825d91000000053814c931000000052aa8c67100000004927a6071000000047f5dcc7100000003dfca08e100000002fbc3caa10000000261e46c01000000037fb504f100000002ca6a2c610000000217bd8c610000000216e59351000000017dde2dc1000000017dde2dc1000000011749440100000001286521510000000133d50aa100000000addd5e710000000099ee3ce10000000080436f11000000003351e4010000000099df5ea100000000334a74e100000000334a74e1000000000000000,0xe76c404000100000050000000000000500000000001ceb00000000000004000160000000058000000001f6a9c201002014005000b0000007c000000000000039d60000000000000020000000000000000039d6000000000000000028000000014000000000000000002,8⟩,
  ⟨⟨[0,0,1,1,7,7,31,13,31],⟨[0,1],[]⟩⟩,[(6852,.height 8),(36035,.vote 1 2),(2776,.vote 5 6),(28382,.vote 6 7),(22515,.vote 7 8),(676,.both 5 6),(1081,.nested 6 7),(1683,.both 7 8)],0x1000000082a1b2b110000000766119f110000000769248b010000000699269141000000084594488100000006bd81308100000006d40bf2e1000000060628eef100000005ebdc6181000000056aadf2e1000000055fe1741100000004c01725e100000004a98c638100000004091550610000000303cc7621000000028739f6a1000000036e7937b100000002b559643100000001fe57a9e100000002240ecbf10000000181d026e10000000181e61fe1000000012ed9cae100000000f90fa921000000007c87efc10000000067cfae3100000000298660e1000000007c7c868100000000297b2e010000000029862a81000000000000000,0x79db10100008000001400000000000050000000003996000000000000000002800000001400000000f3d9c4080000a0008000a00000d8000000000001ccb0000000000000000000000000000000399600000000000000002800000001400000000000000002,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,13,39],⟨[0,1],[]⟩⟩,[(6020,.height 8),(28812,.vote 1 2),(19592,.vote 4 5),(13355,.vote 5 6),(17383,.vote 6 7),(11772,.vote 7 8),(991,.nested 6 7),(2076,.both 7 8)],0x1000000084248e8c100000007960d1cc100000007960d1cc100000006e9d150c1000000086bbbee010000000713445601000000072a2ca20100000006727cb001000000059159b8c100000005031ccc0100000004ef359281000000044fca6cc10000000438e220c10000000393bce801000000027f5fde41000000021ba1de8100000003c4ece4c10000000330a54c810000000208161c01000000019b9cf6c100000001782c16810000000156e1bac100000000ea6895810000000145933c81000000011b5c6181000000010474158100000000d48327810000000046d0b381000000006a52a0c10000000046e1c081000000000000000,0x3b4e006403a684101401000000000000000001d300201900000000000000000000000769c001901d3040000012001a60000000698000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,31,13,47],⟨[0,1],[]⟩⟩,[(5645,.height 8),(27833,.vote 1 2),(19052,.vote 4 5),(13166,.vote 5 6),(19904,.vote 6 7),(11871,.vote 7 8),(817,.nested 6 7),(1712,.both 7 8)],0x100000007c57ed5c10000000723fd9ec10000000723fd9ec100000006827c67c100000007eeded3c100000006abdc65c100000006bebf95410000000613ccc681000000053f79f9c100000004bde7290100000004a47e5e2100000004168df94100000003fc778bc10000000368018b810000000270a1fa01000000020ae8b00100000003907d67010000000302bf644100000001e7435ec1000000017a56d6c1000000015d1efb0100000001552c140100000000e83f8c0100000000e9af8f4100000000af42e781000000003a6998010000000057a79341000000003a6fb781000000000000000,0x7b4e040c801d990840c80008000000000000000000769c000906a000000000000000000000000001ed38100d303b3210001000240001a6000000000d3000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,31,13,55],⟨[0,1],[2]⟩⟩,[(27761,.vote 1 2),(24031,.vote 6 7),(8777,.vote 7 8),(471,.successor 5),(6121,.nested 6 7),(12829,.both 7 8),(20009,.late 2 9)],0x10000001400f02ee100000011c479e3e100000010753c94310000000f8e302fa100000012dbf9d4f10000000f969dd5510000000ef0917d910000000dae635ea10000000d20df20010000000b1db13f510000000e7008c1310000000c9db23be10000000c462276610000000a42edc32100000005fc4d00b100000005217bdf6100000007e2dd5c51000000077b9455f100000005b35e930100000005c670ff710000000446919f410000000290b79d9100000001b5d8d7210000000649ab85710000000521633dc100000001b5ca312100000001b5cedb81000000000000000,0x440000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,13,55],⟨[0,1,2],[]⟩⟩,[(6328,.height 8),(42108,.vote 1 2),(4440,.vote 5 6),(26044,.vote 6 7),(20169,.vote 7 8),(294,.nested 6 7),(616,.both 7 8)],0x100000007546ea52100000007555be6d100000006964578010000000821c9058100000006b7b1b58100000006be7d978100000006060bfe8100000005fe8cab01000000058b26490100000005831b2b4100000004d2829e8100000004ce4df581000000041b5ca20100000003476b518100000002a7e23701000000037c00da0100000002ce114381000000022021ad01000000022021ad0100000001737db30100000001eb8f6c8100000001496f1901000000004d491e01000000003f0f570100000000150405010000000015074d01000000000000000,0x3b30000000000000000000000000000000000001769c00004000000000000000120000000000069800000000000000000000000000000002,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,13,63],⟨[0,1],[2]⟩⟩,[(23604,.vote 1 2),(29317,.vote 6 7),(7407,.vote 7 8),(474,.successor 5),(6158,.nested 6 7),(12908,.both 7 8),(20131,.late 2 9)],0x1000000142023580100000011e02f7f01000000108ee6da910000000fa67327a100000012f96306a10000000faeebfec10000000f07dc21210000000dc3b83a010000000d35576d810000000b2f044cc10000000e78f42fa10000000cb1589e010000000c22f7d1810000000a52e8d08100000006059c7241000000052976268100000007eefdf82100000007871d4ec100000005bc28458100000005cf53c9e1000000044d273a210000000294a8f0c100000001b877d581000000052981500100000001b8867b8100000001b8745901000000000000000,0x2b000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,13,63],⟨[0,1,2],[]⟩⟩,[(6378,.height 8),(42384,.vote 1 2),(4584,.vote 5 6),(26322,.vote 6 7),(19363,.vote 7 8),(313,.nested 6 7),(657,.both 7 8)],0x100000007635bebf1000000076458afa100000006a35ce651000000083338de3100000006c645223100000006cd82bd5100000006136a11c1000000060af787710000000595d6a0c1000000058b67f00100000004da5c466100000004d31eab410000000421a549a1000000034a39637100000002aab094e10000000382222a1100000002d342b551000000022463409100000002246340910000000176e57aa100000001ec6b3fd1000000014a1f13a10000000043480ec10000000016726da10000000016633381000000000000000,0xecc0000000000000000000000000000000001da70002000000000000001200000001a600000000000000000000000000002,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,13,95],⟨[0,1],[2]⟩⟩,[(41467,.vote 1 2),(4000,.vote 5 6),(17880,.vote 6 7),(5699,.vote 7 8),(4869,.wait 5 6 5),(3896,.nested 6 7),(8431,.wait 7 8 7),(13757,.late 2 9)],0x10000000e0a93fbd10000000c80fcb4d10000000bad861af10000000b04767d310000000e1aab70810000000bdaf37c610000000b6c78dac10000000a90eb40e100000009ecedd721000000094d2b7d1100000007d725d07100000007249922a100000006bf9d2a6100000005f3d17e8100000005f3bf77c10000000392423641000000050654ca8100000004c326b7c1000000042abe9ac1000000026199210100000001c931040100000002f9deacf10000000130c1940100000002f9db85c10000000130bf0e410000000130bd5cc1000000000000000,0x40000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,13,95],⟨[0,1,2],[3]⟩⟩,[(45847,.vote 1 2),(3451,.vote 5 6),(16478,.vote 6 7),(5436,.vote 7 8),(4529,.wait 5 6 5),(3623,.nested 6 7),(7842,.wait 7 8 7),(12795,.late 3 9)],0x10000000ba11809e10000000adc6af6c10000000a3f2e22c10000000d167946610000000aff0397810000000a98416e6100000009cc0f2561000000093b356a41000000089b1c8291000000074abc6d0100000006a4ae9e810000000646c3b48100000005893b2b8100000005893c7f11000000035254458100000004ac1b9041000000046da9b40100000003dff6adc10000000236cdedc100000001a91ae78100000002c4974bb1000000011b69b60100000002c4b43811000000011b80d981000000011b75b9c1000000000000000,0x1000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,13,95],⟨[0,1,2,3],[]⟩⟩,[(4200,.height 7),(2445,.height 8),(77811,.vote 1 2),(105,.vote 5 6),(7439,.vote 6 7),(3884,.vote 7 8),(84,.successor 4),(2277,.both 5 6),(1755,.nested 6 7)],0x100000005f3259d81000000052f3d2c4100000006cec9cbe100000005528eede1000000056ba9ee6100000004a8300231000000047faebef100000003fac5b4f100000003b19c4d710000000347785dd10000000324c06d5100000002bb86c0a100000002bb796ba100000001a3b64a0100000002ad3151a1000000022fab1c7100000001d84ea6410000000117daa5d100000000d1dcbfa1000000015db6d8a1000000008be76e01000000015db6d8a1000000008be76e01000000008bde0c21000000000000000,0x200000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,13,127],⟨[0,1],[2]⟩⟩,[(29789,.vote 1 2),(33585,.vote 6 7),(12118,.vote 7 8),(3549,.both 1 2),(6774,.wait 7 8 7),(14184,.late 2 9)],0x10000000e249d00010000000cfbce77910000000ddd5819d10000000c3e7a0e610000000dfadb6d610000000b8b6aba210000000c6be619a10000000ac3f010410000000a9f946dc1000000091bf387010000000b6a79986100000009efef9a4100000009cb93f7c10000000847f3110100000005cbfa748100000004f7f9fe8100000004f7fc44210000000424024e01000000035001d801000000035001d801000000027c016201000000027c01620100000001a800ec0100000001a7f82681000000000000000,0x4000000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,13,127],⟨[0,1,2],[3]⟩⟩,[(34995,.vote 1 2),(30922,.vote 6 7),(11339,.vote 7 8),(3294,.both 1 2),(6287,.wait 7 8 7),(13163,.late 3 9)],0x10000000c0c79b5010000000cddd74e610000000b5ccd7b710000000cf92ce9a10000000ab69bab410000000b86fce26100000009fd83a7a100000009dbc52b6100000008740bb8810000000a981427710000000938ca53a100000009170bd76100000007af52648100000005611bda41000000049c628641000000049c5943a100000003d79ea4010000000312e550010000000312e55001000000024e2bfc01000000024e2bfc01000000018972a80100000001897d3641000000000000000,0x2000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,13,127],⟨[0,1,2,3],[]⟩⟩,[(3316,.height 7),(3316,.height 8),(74162,.vote 1 2),(13129,.vote 6 7),(6076,.vote 7 8)],0x1000000064cd0dc01000000058f12a401000000070a8f1401000000058f12a401000000058f12a40100000004d1546c0100000004d1546c01000000041396340100000005303388010000000472755001000000047275500100000003b4b71801000000029819c40100000002393aa80100000002393aa80100000001da5b8c01000000017b7c7001000000017b7c7001000000011c9d5401000000011c9d540100000000bdbe380100000000bdbe3801000000000000000,0x24000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,13,141],⟨[0,1],[]⟩⟩,[(4084,.height 5),(36758,.height 8),(10148,.vote 6 7),(16337,.gap 5 7),(16337,.nested 6 7),(16337,.successor 7)],0x100000025a81fb44100000021179ff64100000021179ff6410000001c87203841000000272da395e1000000217902fe0100000026098665810000001f30c4f3c1000000191ac069c1000000191ac328e1000000136621a6a1000000148a4455410000000ff9c0edc10000000ff9c2c2810000000f36ff240100000006d8bf9d010000001f30cb0e41000000191ac99181000000148a4455410000000f3705dac10000000b6943eee10000000b693f5b0100000004907fbe0100000013c7876d810000000f3705dac10000000b6943eee100000006d8c51b41000000049083678100000004907fbe01000000000000000,0x100000,4⟩,
  ⟨⟨[0,0,1,1,7,7,31,13,143],⟨[0,1],[]⟩⟩,[(4083,.height 5),(36745,.height 8),(10179,.vote 6 7),(16331,.gap 5 7),(16331,.nested 6 7),(16331,.successor 7)],0x100000025a4cd2de10000002114b3f9e10000002114b3f9e10000001c849ac5e1000000272a27dca1000000217609460100000026061ed0810000001f2dfad741000000191888c9410000001918860a210000001364685de100000014886bebc10000000ff85661410000000ff8548c810000000f35a9580100000006d825ce010000001ff0a39ac100000019187fa18100000014886bebc10000000f35a2a1410000000b683a6e210000000b683f020100000004901934010000000f35a2a1410000000b683a6e2100000006d8204fc10000000490158a810000000490193401000000000000000,0x100000,4⟩,
  ⟨⟨[0,0,1,1,7,7,31,13,159],⟨[0,1],[]⟩⟩,[(1412,.height 5),(38219,.height 8),(5830,.vote 6 7),(1343,.successor 3),(19075,.gap 5 7),(16389,.nested 6 7),(17732,.successor 7)],0x10000002540c237a100000020f95487a100000020f95487a10000001c650dfda100000026142bebe1000000209479220100000025758d89810000001ebd95a5c10000001909120bc100000018cf672ae1000000133c80e9a10000001427e7ab410000000fe084f7c10000000fba130c810000000f4395cc0100000006de69cf0100000021c56c12b10000001ae707c1f1000000149b2cf2410000001006e3a9210000000b72a29d610000000b72b059010000000494468a010000000b72a29d6100000004943b8d810000000494468a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,31,13,175],⟨[0,1],[]⟩⟩,[(44857,.height 8),(16694,.vote 6 7),(25633,.nested 6 7),(12816,.successor 7)],0x10000002ffba0c3c10000002af84248c10000002baf987d01000000259938b3a10000002cc299cb6100000026ac3a02010000002af83f3b8100000023cede23c10000001f82d8ea410000001ca57d0c010000002204891221000000203a2e82410000001bee2948c10000001910cd6a810000000e52badc810000000abe0b3b0100000026322ce4010000001f08c4794100000017df5b724100000017df5caac100000011e7850ae10000000abe19e10100000007296696010000000abe1f5f4100000007296a3f81000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,31,13,191],⟨[0,1],[]⟩⟩,[(44878,.height 8),(16655,.vote 6 7),(25645,.nested 6 7),(12822,.successor 7)],0x1000000300160eec10000002afd68a4c10000002bb4d4d201000000259dba44210000002cc7f715e100000026b0dc88010000002afd65978100000023d328c5c10000001f869fb6410000001ca8ebf40100000022089cc5a1000000203e0b47410000001bf18237c10000001913ce75810000000e547250810000000abf54d20100000026b10935810000001f86c510c100000017e237de410000001913ee80a100000011e9aa5be10000000abf637801000000072a425001000000072a45f981000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,31,13,223],⟨[0,1],[]⟩⟩,[(33196,.height 8),(20619,.vote 6 7),(7216,.successor 3),(20206,.gap 5 7),(5773,.nested 6 7),(12990,.successor 7)],0x10000002042aeb7a10000001d5b6383a10000001d5b6383a100000018d7312fa10000001b954c90e100000017df8939010000001b1969c88100000016952e4cc100000016951371c10000001331ff17e10000000fcecc87a10000000d8cc119410000000d8caec9c10000000b4a9ec7810000000f0e0e2f0100000006c65a24010000001ac69233e10000001573ea7b2100000010efb9adc10000000b73c4d64100000008633647810000000b4a7dd20100000004843254010000000484325401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,31,13,255],⟨[0,1],[]⟩⟩,[(35008,.height 8),(64992,.vote 6 7)],0x1000000271fde8001000000233648400100000023364840010000001f4cb2000100000023364840010000001f4cb200010000001f4cb200010000001b631bc0010000001b631bc00100000017798580010000001b631bc00100000017798580010000001779858001000000138fef40010000000fa65900010000000bbcc2c0010000001779858001000000138fef40010000000fa65900010000000fa65900010000000bbcc2c0010000000bbcc2c00100000007d32c8001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,31,15,2],⟨[0,1],[]⟩⟩,[(13864,.height 8),(735,.vote 5 6),(29195,.vote 6 7),(37787,.vote 7 8),(3767,.wait 5 6 5),(6309,.nested 6 7),(8344,.nested 7 8)],0x10000000fbe811c510000000df62bd2510000000d6e885dc10000000c211afb310000000d9de16b410000000c6abfee410000000bf3634a410000000ad9a6bd210000000a705bc861000000090be5c631000000091970f9a1000000080092344100000007a651f4c10000000676e31f8100000005631bf6d1000000036384f6010000000574a5b5d100000004bc89cb2100000003891ed0c100000002b173f06100000002b187fb51000000013bdb600100000008ddbddac100000007b35640c100000006930a9fe100000006dd64be4100000005ea393d210000000580ee486100000004ba65f631000000042a0379a100000003af1264410000000354d224c100000002c350ff81000000024d7786d100000000ebce36010000000326ce9b21000000026ce26f3100000001618edd4100000000ebb4938100000000ebc49c41000000000000000,0x1d5300000000000000000000000000000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,15,3],⟨[0,1],[]⟩⟩,[(12922,.height 8),(1430,.vote 5 6),(29553,.vote 6 7),(40785,.vote 7 8),(3131,.wait 5 6 5),(5244,.nested 6 7),(6935,.nested 7 8)],0x10000000e7e2b1c810000000d3e11ebc10000000ccd5600810000000b8e95b2910000000cf8f394210000000bd1a792010000000b6e72d7810000000a5c42bc610000000a04bdf36100000008c02a715100000008d049dd0100000007bed326410000000773cf0c41000000064f974f0100000005425b70b100000003711fa08100000004ecf1e691000000048afbc691000000034062d20100000002a1208e8100000002a12d2691000000015694320100000006666b94610000000576cecac100000005cc0cb1010000000501f1f46100000004aa6d2b61000000041123c2510000000375f91501000000030fcc774100000002c4c85d41000000024bdab90100000001e9e8f3b100000000c3f73c8100000002adc4f341000000022739ab110000000125e2600100000000c3ec400100000000c3f65341000000000000000,0x76b30000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,15,5],⟨[0,1],[]⟩⟩,[(12164,.height 8),(28783,.vote 1 2),(18146,.vote 6 7),(14712,.vote 7 8),(8152,.both 1 2),(3198,.wait 5 6 5),(6179,.nested 6 7),(8152,.nested 7 8),(514,.slope 5 6)],0x100000009d1bf000100000009701ab3810000000e282f4db10000000a4dd614d10000000b64d9b2810000000868403c810000000c81c9e081000000092b7f7a0100000008c45ff0c1000000077a67b0c100000007a36d4b6100000006b9995ec100000006613532410000000561483a81000000047bc4d72100000002b0a5f20100000004ee94ee2100000003e4452b8100000002fd33b941000000023de74021000000023deb52a100000000e591880100000009751898a10000000644c730d10000000878bafc810000000595395a01000000052e19d0c10000000456ea54c1000000040d272b6100000003961c02c1000000033db7d64100000002b093a281000000023dd9032100000000e582e20100000002e4b0b4010000000219231fc1000000015854cdc100000000e58dde8100000000e5912081000000000000000,0x72800000000000800000000000328000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,15,7],⟨[0,1],[]⟩⟩,[(8339,.height 8),(47687,.vote 1 2),(15844,.vote 6 7),(15805,.vote 7 8),(2520,.wait 5 6 5),(4221,.nested 6 7),(5582,.nested 7 8)],0x100000008d3a4cfc100000007e51026c100000007e51026c10000000721bcdd8100000008dccc648100000006ffa3128100000006ffa31281000000065def82c100000006177d7401000000053cc356e100000005402987a1000000049f0a46c10000000462a8834100000003b270d1810000000314b4214100000001d93de70100000003637d328100000002c5c9a641000000020dc6ffc1000000018a569f61000000018a58ee01000000009dc1be01000000045bd5068100000003e6e88ac100000003a0767c0100000003149d3de100000002c9228fa10000000276e42dc1000000023a826a4100000001d92b9781000000018a4fc641000000009dba6b01000000020db949c1000000018a4b326100000000ec922241000000009db6c181000000009db89a01000000000000000,0x1d50000000000000000019400000000000000000001d73010000002000800000ca000000000000000000328000000000000000002,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,15,9],⟨[0,1],[]⟩⟩,[(10256,.height 8),(59903,.vote 2 3),(7922,.vote 6 7),(6355,.vote 7 8),(151,.wait 5 6 5),(5321,.nested 6 7),(6923,.nested 7 8),(3167,.slope 5 6)],0x10000000a53a404f1000000092e36d4f10000000853231431000000070f262c7100000008f41ac671000000079d293231000000079d293231000000066cae65d100000005bd8787d100000004ef4609b100000005d97cef0100000005965aa78100000004e733c981000000047847ca8100000003b9805271000000023c22108100000002f2b4d48100000001f46f2981000000027bbedac100000001dcceaee100000001dcbacb5100000000beb73e01000000053a8690710000000442f09b310000000442f09b310000000371d16dd10000000253c4b0b100000002fad94e81000000023c22108100000001dcb6377100000000beb394810000000135b8d5e1000000007705e301000000011e185b4100000000bebae78100000000beaafe41000000000000000,0x1ed1830006003280000003da020200010008000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,15,11],⟨[0,1],[]⟩⟩,[(7599,.height 8),(11321,.vote 1 2),(58351,.vote 2 3),(836,.vote 4 5),(5825,.vote 6 7),(4521,.vote 7 8),(3948,.nested 6 7),(5132,.nested 7 8),(2467,.slope 5 6)],0x10000000793b7620100000006ba4ea501000000060c31e4010000000527f628010000000744aa91010000000591d9170100000005486f250100000004aff86201000000042e146e0100000003959dab010000000454379d010000000422ceb00100000003a0eabc01000000034f08d20100000002c1d07a0100000001a77d1601000000021d3ab0010000000160fa8c8100000001d6a5d7010000000160fa8c810000000160e83d01000000008d29b20100000003169d7601000000027b519a0100000001a78bbc010000000234bcc10100000001a78bbc010000000160e83d01000000008d29b20100000000d3d484010000000046a37f0100000000d3d48401000000008d385801000000008d29b201000000000000000,0x39a3c74c6301cd1087358c18030030007b588200400101000000000020000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,31,15,13],⟨[0,1],[]⟩⟩,[(8210,.height 8),(42260,.vote 1 2),(3908,.vote 2 3),(20123,.vote 6 7),(14619,.vote 7 8),(83,.successor 4),(2253,.both 5 6),(3671,.nested 6 7),(4872,.nested 7 8)],0x100000008c2221fa100000007d73e49a100000007cacbe1d100000006c8335b8100000008e5055ee1000000070f3db2e10000000754ef7ee100000006689154b100000005cee8c87100000005508327f10000000514e9d77100000004c623855100000004426e7ad100000003dc3793a10000000337843ae100000002086b8a01000000033af02c7100000002bda92b210000000218fecad1000000019bb9d581000000019bbe696100000000bf007c0100000003f96d50e1000000036c8f64b100000002b40175f10000000229a1d351000000019f361fa1000000015a0304e1000000008a6a920100000001cd4faeb10000000159f708f100000000cf976651000000008a60fba1000000008a64a521000000000000000,0x1e6588200080000000200000e68000000000400001000001e7ac41000402004003a800000001da00000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,15,15],⟨[0,1],[]⟩⟩,[(5482,.height 8),(25444,.vote 1 2),(38580,.vote 2 3),(5197,.vote 4 5),(9901,.vote 6 7),(7530,.vote 7 8),(60,.successor 4),(1629,.both 5 6),(2655,.nested 6 7),(3523,.nested 7 8)],0x100000006439a594100000005a6c2fb410000000578cf901100000004dae386910000000622190e3100000004e86a523100000004e86a5231000000047ce79a4100000003cb187cb1000000037cb457b100000003449eab510000000318aad69100000002b96c8391000000027c84f2a100000002126585810000000144410881000000028be0b86100000001d4657721000000015fb02b01000000010940530100000001093297610000000070184a0100000002bc86724100000001f45f54b1000000019055d391000000012c3c14a100000000fa28cc810000000064107481000000019055262100000000fa36317100000000962cb05100000000641b2ba10000000064102f21000000000000000,0x3ccb1c0c000f6a6240768800040008000040000003b44100060006000000001e7363830021ed484079d620803000800007680000000000,9⟩,
  ⟨⟨[0,0,1,1,7,7,31,15,23],⟨[0,1],[]⟩⟩,[(6032,.height 8),(36131,.vote 1 2),(3331,.vote 5 6),(26173,.vote 6 7),(27630,.vote 7 8),(138,.both 5 6),(221,.nested 6 7),(344,.both 7 8)],0x1000000079dd0bac100000006f13d0ac100000006f13d0ac1000000063d943ac100000007b179d5c100000006585275c100000006585275c100000005ae56e92100000005aaa6b261000000052e0534c1000000053daa1e410000000498215a610000000494f806e100000003ee3608c100000002afbfafc10000000296517f01000000021b424601000000017157fcc100000001fd9363a10000000157e622810000000157decf810000000146eaaf0100000000310646a10000000032e9e6c1000000001cc2a261000000001975fbc1000000001533bd9100000000087c210100000000197583c100000000087db9c100000000087a1041000000000000000,0xbeb2c008008030008000b80000006000000005c0000000000000005eeb00000001000c0000c0000000b8000000000000002e000000000000000176dace0040020001600160000ca000000001ad000000000000000002f758000000020010004000001600000000016000000000017deb0000000002000400008000000b000000000000f000000000000000000002,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,15,31],⟨[0,1],[2]⟩⟩,[(34669,.vote 6 7),(14766,.vote 7 8),(5969,.both 5 6),(9550,.nested 6 7),(14866,.both 7 8),(20181,.late 2 9)],0x1000000144789a331000000120627943100000010a5a50f110000000fa6296ed100000010f57dd1c10000001037de88610000000f01a91d810000000e669b27510000000d7e47eab10000000c2ca1afd10000000b679a3fe10000000a66588891000000099f35c2510000000897fb74e1000000072951fa31000000044c00dfc100000008077048110000000671e3734100000004ab9a09e100000003949752d10000000394a07a91000000016ea6134100000007295c6c71000000044c093b210000000394b2ca11000000016eb4b9410000000394989d51000000016e9fc8a1000000016ea71ba1000000000000000,0x3a800000040000000000018000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,15,31],⟨[0,1,2],[]⟩⟩,[(5292,.height 8),(41437,.vote 1 2),(3095,.vote 5 6),(26113,.vote 6 7),(22865,.vote 7 8),(235,.both 5 6),(376,.nested 6 7),(586,.both 7 8)],0x10000000604d18e310000000604d18e3100000005662b976100000006b0db342100000005820bac2100000005820bac2100000004ef0e5a3100000004e5e7d4910000000484378fb100000004784e350100000003ed818a3100000003e5a9a9f1000000035aa0ff210000000259463a61000000022df808c100000001eac627810000000157eb75a100000001b84042f1000000012c9d4401000000012c9d4401000000010fbe78410000000056bf7a61000000002b6596610000000024251da1000000000e7b1841000000002b4e31a1000000000e6f65e1000000000e6f65e1000000000000000,0x3af762020020580040002e00000002000000002e0000000000000000f5ee7110800a02c002c00000654000000ce800000000000000075aa700000014000a0000500002c0000000005800000002,9⟩,
  ⟨⟨[0,0,1,1,7,7,31,15,39],⟨[0,1],[]⟩⟩,[(4889,.height 8),(27289,.vote 1 2),(18209,.vote 4 5),(13370,.vote 5 6),(19170,.vote 6 7),(16429,.vote 7 8),(208,.nested 6 7),(436,.both 7 8)],0x100000007002fc18100000006744fa68100000006744fa68100000005e86f8b810000000708e3544100000005f1231e4100000005f1231e410000000567aa958100000004d0af5581000000044b1b3b010000000446edb9e100000003bdbe440100000003b8ef1f81000000032e8be081000000028ccdb5c1000000021027198100000002b1fe854100000001a4506f410000000125d46681000000011e641a81000000017f1ef3410000000100a2ea810000000044620fe1000000003b840f410000000036b4eac1000000002ca32101000000000ee14481000000001650e401000000000ee09801000000000000000,0x1da702003200074c8182016400001000800000000008000000000e9800048006a0100000000000048000000000240000000000769c020034c0013b3222c0000900009000001a6000000000000003a60000012000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,15,47],⟨[0,1],[2]⟩⟩,[(6490,.vote 5 6),(42707,.vote 6 7),(14060,.vote 7 8),(439,.successor 5),(5704,.nested 6 7),(11955,.both 7 8),(18645,.late 2 9)],0x1000000147fcbb871000000126a5ba9710000001124ad9ba10000001049b8a031000000114377b1c100000010944718610000000f75aded810000000ecd5670d10000000e2b1a5c510000000c88b52b310000000d74052ef10000000bf3c22b410000000b3d9a8d81000000098fcda2610000000593cbb45100000004c7e490a1000000072bda377100000006098a9e41000000054fe9c65100000003fbeec4910000000263e823710000000197f6dae1000000065fe22d3100000004c7e911c10000000197f6dae10000000263f90a010000000197fb5c01000000000000000,0x3a600000000480000000000000d300000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,15,47],⟨[0,1,2],[]⟩⟩,[(4857,.height 8),(34689,.vote 1 2),(17543,.vote 4 5),(12227,.vote 5 6),(17011,.vote 6 7),(12612,.vote 7 8),(342,.nested 6 7),(718,.both 7 8)],0x1000000065563cf81000000065563cf8100000005ca6e148100000006f1af076100000005dbc3916100000005dbc391610000000554c2944100000004b4829e810000000436eda281000000042c48852100000003a985af01000000039e972881000000031918b0c1000000026a22152100000001f83eb44100000002a736f3e100000001a1eadce1000000012d0271410000000120c756c10000000164c3586100000000efdaecc10000000062077261000000004987ea81000000001888dac10000000024b14f810000000018763501000000000000000,0x1dac0032001d321081200008000000000000000000000ed381006a001d32100000012000032000000003a600024048000000000000000000000002,8⟩,
  ⟨⟨[0,0,1,1,7,7,31,15,55],⟨[0,1],[2]⟩⟩,[(39862,.vote 1 2),(20328,.vote 6 7),(7007,.vote 7 8),(392,.successor 5),(5092,.nested 6 7),(10673,.both 7 8),(16646,.late 2 9)],0x100000010a44243210000000ec80351210000000d9d7f2ad10000000cf0e8f1210000000fb08852d10000000cf7e96b110000000bf80a6ed10000000b61bee4e10000000aec043d41000000093f6b87110000000c02ca29d10000000a7ed581210000000a35fe0b21000000088961ec2100000004fac4cb710000000444b45ee100000006399009f100000004be0b8fc100000004cde34e31000000038e8dc9010000000222535dd1000000016c3c1fa1000000053b2b9c710000000444ad8d41000000016c3c1fa1000000016c354e01000000000000000,0x2200000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,15,55],⟨[0,1,2],[3]⟩⟩,[(47567,.vote 1 2),(17721,.vote 6 7),(6196,.vote 7 8),(341,.successor 5),(4427,.nested 6 7),(9278,.both 7 8),(14470,.late 3 9)],0x10000000cd95abc810000000bd5dc63810000000b3fd7eb110000000da379bf210000000b45eb27610000000a677edb2100000009e4dbf901000000097e828fc10000000809f043610000000a70c103c1000000091f86df8100000008e032b701000000076ba0e841000000045418d82100000003b5ca78410000000569537a61000000041f65d741000000042d26927100000003178d049100000001dae63761000000013c98d2c1000000048c1bd56100000003b5d67001000000013c98d2c1000000013ca4ca81000000000000000,0x22000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,15,55],⟨[0,1,2,3],[]⟩⟩,[(3346,.height 7),(1859,.height 8),(84682,.vote 1 2),(6111,.vote 6 7),(2515,.vote 7 8),(1487,.nested 6 7)],0x1000000046e9cd0c100000003d7ec75e1000000050712f78100000003dd3dd98100000003dd3dd9810000000352f611c1000000033db0834100000002b368bb8100000003a2bcbce1000000031dc658c1000000030880ca41000000027e39028100000001744e0f01000000013f1e560100000001d402ab4100000001628dfdc1000000017447a6610000000109ea0921000000009f8f2b01000000006a5f7201000000019432bb41000000013f1aac81000000006a5f7201000000006a5bc881000000000000000,0x88008600143010a1800400,9⟩,
  ⟨⟨[0,0,1,1,7,7,31,15,63],⟨[0,1],[2]⟩⟩,[(39581,.vote 1 2),(20561,.vote 6 7),(6841,.vote 7 8),(395,.successor 5),(5125,.nested 6 7),(10742,.both 7 8),(16754,.late 2 9)],0x100000010bffe7c010000000ee0a886010000000db4348e710000000d06842b110000000fcaad6f210000000d0d897be10000000c0c0183210000000b74bf7c810000000afe41b141000000094edd8fe10000000c0b59ef910000000a902f63010000000a19b197c100000008977e5641000000050319b6a1000000044bc145410000000643f0e66100000004c5f4cbc100000004d5d74ef100000003947123110000000225e76ae1000000016e95c1c1000000044bbd1101000000016e95c1c1000000016e918d81000000000000000,0x2200000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,15,63],⟨[0,1,2],[3]⟩⟩,[(47268,.vote 1 2),(17933,.vote 6 7),(6032,.vote 7 8),(344,.successor 5),(4466,.nested 6 7),(9360,.both 7 8),(14598,.late 3 9)],0x10000000cf67638810000000bf0ac3ce10000000b5953f0c10000000dc25ee9c10000000b5f7502010000000a7f1105c100000009fb45da810000000994055581000000081c271e010000000a7e91cac1000000093432c48100000008ccf23f81000000077c71dd01000000045de9a50100000003be34fa01000000057590b0810000000428b93081000000043698c6c1000000031e8b5e4100000001df1b1301000000013f66fe0100000003be3ce301000000013f66fe01000000013f6ee701000000000000000,0x22000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group47 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,15,63],⟨[0,1,2,3],[]⟩⟩,[(3412,.height 7),(1895,.height 8),(84746,.vote 1 2),(6105,.vote 6 7),(2325,.vote 7 8),(1516,.nested 6 7)],0x10000000484d1050100000003eb2cbe81000000052043f10100000003f098af0100000003f098af0100000003639aef01000000034deb2d0100000002c0ed6d0100000003b4f55981000000032d638a010000000317b3c801000000028ab60801000000017b92690100000001455b040100000001dd1aac010000000169714c01000000017b83c301000000010f14f90100000000a2a62f01000000006c6eca01000000014569aa01000000006c7d7001000000006c6eca01000000000000000,0x22010c002860214300080,9⟩,
  ⟨⟨[0,0,1,1,7,7,31,15,95],⟨[0,1],[2]⟩⟩,[(16107,.vote 1 2),(8768,.vote 5 6),(37636,.vote 6 7),(17141,.vote 7 8),(3995,.wait 5 6 5),(3995,.wait 7 8 7),(12359,.late 2 9)],0x10000000e159576d10000000cb3fd71d10000000bf6040e310000000b5d1e09710000000de4b5dbc10000000bdf7f35610000000b2185d1c10000000a935869a10000000a6875f721000000099954090100000008847cc63100000007a545ed21000000078fd4b3e100000006ab418c81000000071d93282100000004b738cb41000000045a530e4100000003dd538b4100000002664a4d0100000001e94aca01000000038ec9941100000001de978801000000027118542100000000fa09bb4100000000fa09bb41000000000000000,0x2010801000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,15,95],⟨[0,1,2],[3]⟩⟩,[(24498,.vote 1 2),(7731,.vote 5 6),(33933,.vote 6 7),(15492,.vote 7 8),(3602,.wait 5 6 5),(3602,.wait 7 8 7),(11142,.late 3 9)],0x10000000b73b3a7e10000000ac86f3ba10000000a3e97d3a10000000c866e0e010000000ab42596410000000a08e12a010000000988b45fc1000000096209e8c100000008a751260100000007adb5b42100000006e47d04c100000006d127c941000000060319cb01000000066a354ec1000000044053578100000003ec7f6181000000037bd49b810000000229b8ee0100000001b90e280100000003351aa76100000001af71380100000002339a42c100000000e170e78100000000e170e781000000000000000,0x80420040000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,15,95],⟨[0,1,2,3],[]⟩⟩,[(2833,.height 7),(1649,.height 8),(78568,.vote 1 2),(1590,.vote 2 3),(1152,.vote 5 6),(8226,.vote 6 7),(3206,.vote 7 8),(56,.successor 4),(1536,.both 5 6),(1184,.nested 6 7)],0x1000000040345e0010000000387dfc20100000004b6683c0100000003b5f1f00100000003b5f1f001000000034303ca01000000032289600100000002dd947c01000000027dbf660100000002362a3401000000021ed1a40100000001d7d57e0100000001d7c67681000000011b11d2010000000179722201000000014a582f0100000000bcbd1c01000000008d96090100000000ebe24781000000005e5b460100000000ebe24781000000005e5b4601000000005e59c001000000000000000,0x42220040100008000011040001104038000,9⟩,
  ⟨⟨[0,0,1,1,7,7,31,15,127],⟨[0,1],[2]⟩⟩,[(37400,.vote 1 2),(34806,.vote 6 7),(11003,.vote 7 8),(5428,.wait 7 8 7),(11364,.late 2 9)],0x10000000c5bea6d810000000b16ca01810000000a4afeffc100000009cf3c11410000000bb217748100000009d6849e010000000927d69c81000000089ff54b810000000882d31881000000074c43c601000000092567814100000007f620bb8100000007d8fe888100000006a26f360100000004a4e0bb0100000003fb0c2b01000000035126d00100000002a752400100000002a752400100000001fd7db00100000001fd7db0010000000153a920010000000153b9eb01000000000000000,0x22000000000000000000000000000000000100000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,15,127],⟨[0,1,2],[3]⟩⟩,[(43018,.vote 1 2),(31661,.vote 6 7),(10053,.vote 7 8),(4935,.wait 7 8 7),(10332,.late 3 9)],0x10000000a14feb321000000095bb580e100000008eb2fcdf10000000aa231a30100000008f1cf01810000000852fdfb0100000007d77394a100000007bcf6c66100000006a29b59810000000850c6fef1000000073d0ac5a100000007228df7610000000608328a810000000438eae341000000039e82144100000003040c0b010000000269a33c010000000269a33c0100000001cf3a6d0100000001cf3a6d010000000134d19e010000000134ded841000000000000000,0x440000000000000000000000100000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,15,127],⟨[0,1,2,3],[]⟩⟩,[(2290,.height 7),(2290,.height 8),(77365,.vote 1 2),(13517,.vote 6 7),(4538,.vote 7 8)],0x10000000459cbd60100000003d6c2ea0100000004dcd4c20100000003d6c2ea0100000003d6c2ea010000000353b9fe010000000353b9fe0100000002d0b1120100000003953e740100000003123588010000000312358801000000028f2c9c0100000001ca9f3a0100000001891ac4010000000147964e01000000010611d801000000010611d80100000000c48d620100000000c48d6201000000008308ec01000000008308ec01000000000000000,0x2200000020001000000400000300000,8⟩,
  ⟨⟨[0,0,1,1,7,7,31,15,143],⟨[0,1],[]⟩⟩,[(3852,.height 5),(34669,.height 8),(15255,.vote 6 7),(15408,.gap 5 7),(15408,.nested 6 7),(15408,.successor 7)],0x100000023845c0b010000001f3643d0010000001f3643d0010000001ae82b950100000023e02423010000001f920be8010000001f920be8010000001d6afc210100000017ad97940100000017ad88ee01000000124bfb1f01000000135f7806010000000f11671e010000000f115fcb010000000e59a88b0100000006752f550100000017ad6f4b81000000135f620d010000000e59a3a9010000000ac33c93810000000ac33c9381000000044e1f8e010000000e598db0010000000ac32a44010000000675195c01000000044e10e801000000044e10e801000000000000000,0x400000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated47 : group47.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group48 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,15,159],⟨[0,1],[]⟩⟩,[(36578,.height 8),(9517,.vote 6 7),(1925,.successor 3),(19252,.gap 5 7),(15401,.nested 6 7),(17326,.successor 7)],0x100000022bf3046210000001edfc21f210000001edfc21f210000001a922dba2100000021fe7808010000001e1f09e1010000001e1f09e1010000001c9d7736c100000017738c91c10000001720f64be100000011f704f02100000012b7ce45410000000ed863c7c10000000ea1527d810000000e57f5f90100000006745aee010000001947dc3031000000135d2c41410000000f0f8dca210000000ac1f790610000000ac2054c01000000044d9bb8010000000ac1f79061000000044d90bb81000000044d9bb801000000000000000,0x80000,4⟩,
  ⟨⟨[0,0,1,1,7,7,31,15,175],⟨[0,1],[]⟩⟩,[(42107,.height 8),(21802,.vote 6 7),(24061,.nested 6 7),(12031,.successor 7)],0x10000002d0aa788c10000002855f6a7c10000002855f6a7c1000000234b38a9a1000000290210e201000000244d600101000000244d600101000000219cfdcec10000001d946071410000001ae3fe3f010000001feeb9cc210000001e407ef1410000001a37e193c100000017877f61810000000d71ff1f810000000a158042010000001d218907410000001668902e4100000016689166c100000010ce6c97e10000000a15719c0100000006b8f668010000000a15771a4100000006b8fa1181000000000000000,0x1000,4⟩,
  ⟨⟨[0,0,1,1,7,7,31,15,191],⟨[0,1],[]⟩⟩,[(41959,.height 8),(22076,.vote 6 7),(23977,.nested 6 7),(11988,.successor 7)],0x10000002ce20995c1000000283194b0c1000000283194b0c1000000232b60cea100000028dd12ab01000000242c9dc601000000242c9dc601000000217ea2cfc10000001d79aef2410000001acbb3fc010000001fd1ea4f210000001e252c50410000001a203872c100000017723d7c810000000d65d654810000000a0c5fd5010000001d79d44cc10000001654893a4100000017725d87a100000010bf6760e10000000a0c6e7b0100000006b2f4520100000006b2f7fb81000000000000000,0x2000,4⟩,
  ⟨⟨[0,0,1,1,7,7,31,15,223],⟨[0,1],[]⟩⟩,[(31124,.height 8),(25573,.vote 6 7),(6766,.successor 3),(18945,.gap 5 7),(5413,.nested 6 7),(12179,.successor 7)],0x10000001e3f2b48210000001b8647f6210000001b8647f621000000174a3d5021000000191ad970010000001661f61e010000001661f61e01000000152c3bf4c1000000152c3712c100000011ff31d5610000000ed22804210000000cb42570410000000cb421c6c10000000a961e48810000000e1d78d401000000065a0ff901000000141d3728610000000fe12afbc10000000abcd5c84100000007dd3af6810000000a961a9f01000000043c0aa601000000043c0aa601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,31,15,255],⟨[0,1],[]⟩⟩,[(33838,.height 8),(66162,.vote 6 7)],0x100000025d12124010000002209043a010000002209043a010000001e40e750010000002209043a010000001e40e750010000001e40e750010000001a78ca66010000001a78ca660100000016b0ad7c010000001a78ca660100000016b0ad7c0100000016b0ad7c0100000012e89092010000000f2073a8010000000b5856be0100000012e89092010000000f2073a8010000000f2073a8010000000b5856be010000000b5856be01000000079039d401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,39],⟨[0],[1]⟩⟩,[(48656,.vote 3 4),(19696,.vote 6 7),(4086,.vote 7 8),(9187,.late 1 7),(9187,.late 1 8),(9187,.late 1 9)],0x10000001bdc084b010000001a273dc36100000018ba5d1ec100000018ba5d1ec1000000158fef070100000016968726010000001382005b010000001382005b01000000106d7990010000000f66a1f7010000000d58f2c501000000124f99a2810000000e6009d8010000000ca9f7d9010000000ba3204001000000093d946101000000072fe52f0100000007c215800100000005d190200100000006d847fc01000000052235fd01000000031486cb01000000020daf32010000000c521b2c010000000836bcc801000000072fe52f0100000006290d9601000000031486cb01000000020daf3201000000020daf3201000000000000000,0xa000004800000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,47],⟨[0],[1]⟩⟩,[(22927,.vote 1 2),(37839,.vote 3 4),(15756,.vote 6 7),(6509,.vote 7 8),(5656,.late 1 7),(5656,.late 1 8),(5656,.late 1 9)],0x100000011b2f1e00100000010ae1fcd010000000fcd7c88010000000fcd7c88010000000de80730010000000fcd7c88010000000c0291d8010000000c0291d8010000000a1d1c8001000000097b4ab8010000000837a728010000000ced9a4d01000000097b4ab80100000008d978f0010000000795d5600100000005b0600801000000046cbc7801000000050e8e400100000003caeab0010000000436cbe001000000032918e80100000001e57558010000000143a39001000000050e8e400100000003caeab0010000000143a390010000000143a39001000000000000000,0x240003500990000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,55],⟨[0],[1]⟩⟩,[(44242,.vote 3 4),(19040,.vote 6 7),(4896,.wait 3 4 3),(10607,.late 1 7),(10607,.late 1 8),(10607,.late 1 9)],0x10000001ea6600b010000001d3c2e4f210000001ba40b74010000001ba40b740100000018a1b6dd01000000176f48e501000000146cf44e01000000146cf44e01000000116a9fb7010000001379a548810000000f03efda010000001588083f010000000e50f11901000000100544d0010000000bdaafe2010000000bdda5dd0100000007e71fec01000000094ca0380100000005ed57f10100000007e71fec0100000005ed57f101000000038e67f701000000025eeffa010000000a630d5f81000000071ccfee0100000004c0d5ef01000000025eeffa01000000025eeffa01000000000000000,0x100008000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated48 : group48.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group49 : List Query := [
  ⟨⟨[0,0,1,1,7,7,23,31,63],⟨[0],[1]⟩⟩,[(12173,.vote 1 2),(45059,.vote 3 4),(16891,.vote 6 7),(4095,.vote 7 8),(7261,.late 1 7),(7261,.late 1 8),(7261,.late 1 9)],0x100000016b8b044010000001569dae261000000144978cf01000000144978cf0100000011da415a0100000013e4a9ec810000000f6b09e5010000000f6b09e5010000000cfbd270010000000c2c1549010000000a8c9afb0100000010ca83ec010000000bec1502010000000b3c57fe81000000097cdd8d01000000074da65f0100000005ae2c1101000000065de9148100000004be6ec6810000000568ed0401000000040eb1c301000000026f377501000000019f7a4e0100000004de6eea01000000019f7a4e01000000019f7a4e01000000000000000,0x8001120000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,87],⟨[0],[1]⟩⟩,[(30378,.vote 3 4),(4473,.vote 5 6),(7013,.wait 3 4 3),(13065,.both 5 6),(6053,.successor 6),(9111,.late 1 8),(24993,.late 1 9),(4914,.slope 7 8)],0x10000001b715656b1000000199058514100000017dfaa69a100000017dfaa69a1000000144c9ba1f100000015c0b6ae1100000012b9a2451100000012b9a245110000000fce072461000000176c643db1000000113e37a8510000000e626c42810000000988ebc1c10000000e7f8e24810000000988edca110000001238534e910000000cbbf58df10000000a9e96d3e10000000676e31f810000000af91d49e100000004b3ef30a100000007d6623b41000000032292fc010000000c7329a7d100000007d64febc1000000066ab405c1000000032284560100000003228866a1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,95],⟨[0],[1]⟩⟩,[(44537,.vote 3 4),(5820,.vote 5 6),(11382,.both 5 6),(5273,.successor 6),(8943,.late 1 8),(20768,.late 1 9),(3276,.slope 7 8)],0x10000001a42b78e510000001860e09d6100000016d789470100000016d7894701000000136b25db31000000173c1af06100000013ea11136100000013ea11136100000010aff67c4100000012a9c552e10000000f05864d910000000df4cf6c8100000009dc0436810000000b48f84941000000087e6a7c610000000f214db1d10000000b5ff103a100000008a4cd0d0100000005e99fcb01000000098f291c410000000418cc56c100000006d3e9663100000002bb2d420100000006d3e9663100000002bb2d420100000002bb270fc1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,119],⟨[0],[1]⟩⟩,[(1662,.vote 1 2),(60090,.vote 3 4),(12304,.late 1 8),(21397,.late 1 9),(4547,.slope 7 8)],0x100000021e3a2cd410000001fdd9b64610000001e1f714e410000001e1f714e410000001a5b3fcf410000001aa293164100000016970e504100000016970e504100000012d2dcd141000000122ca71a010000000ee6aa90c10000001701baff010000000f795801010000000e68759b010000000bb52682010000000e68759b010000000bb52682010000000aa4441c01000000082541af01000000078854580100000005a63f420100000005a63f420100000003c42a2c0100000005a6553b0100000003c438d201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,127],⟨[0],[1]⟩⟩,[(14972,.vote 1 2),(52137,.vote 3 4),(4577,.late 1 8),(20402,.late 1 9),(7912,.slope 7 8)],0x1000000177eb32f0100000015febd5ae100000014b40b860100000014b40b860100000011e963dd01000000146beb2b010000000f1ebc34010000000f1ebc34010000000c54148b010000000c54148b0100000009896ce2010000000f1ebc340100000009896ce20100000009896ce20100000006bec5390100000009896ce20100000006bec5390100000006bec5390100000003f41d900100000005955df8010000000430067a010000000430067a0100000002caaefc0100000002caa05601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,159],⟨[0],[1]⟩⟩,[(13781,.vote 6 7),(1399,.wait 3 4 3),(20822,.both 6 7),(22353,.late 1 6),(41645,.late 1 9)],0x1000000345d930561000000307e54e1e10000002d32d28a410000002d32d28a410000002608120f2100000031205814610000002a215f4f610000002a215f4f610000002322668a6100000020223ea1b10000001da2bc4d910000001a7b90976100000017a47c0b81000000162426102100000013a4a2564100000016242e9a61000000138774a4610000000c26123e2100000009a68bb8c10000001cf38407a100000011e173b43100000011e17e6101000000094ef22e010000000c7d94a23100000004ff03fbc100000004ff0c8601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,191],⟨[0],[1]⟩⟩,[(53003,.vote 6 7),(10464,.wait 3 4 3),(181,.both 6 7),(36352,.late 1 9)],0x100000027cd1c555100000026ab49d10100000024e61bf50100000024e61bf501000000218f2ec9c10000001f74de8d510000001c90352d510000001c90352d5100000019ab8bcd510000001f957aa5510000001855c322e10000001d818ae9410000001600a522410000001b87d6c4d100000014481f42610000001739c947c100000010342962a100000012bfeb6b110000000c268582210000000c4be99b510000000836507c410000000c301e00010000000820140001000000000b1e3e21000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,223],⟨[0],[1]⟩⟩,[(28689,.gap 5 7),(6966,.late 1 6),(64345,.late 1 9)],0x10000003c46c5d50100000037fea0de61000000344e8c7801000000344e8c78010000002c56531b01000000389cb9f08100000030a480938100000030a480938100000028ac47368100000028237a760100000024b026de810000001c65e0610100000018bbd47c81000000183307bc0100000014bfb424810000002315c09d010000001ed727ab0100000013254de3010000000f292d8b0100000026525a32010000001592c691010000001bf08eb0010000000e61d9b60100000007f8320a01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,31,255],⟨[0],[1]⟩⟩,[(28367,.vote 6 7),(7584,.successor 0),(7584,.both 6 7),(56464,.late 1 9)],0x10000003a05a61a0100000039992704010000003422b0da0100000035d4a69a010000002f8533ea0100000036f459210100000030a4e6710100000030a4e671010000002a5573c10100000028a5db1a010000002425e675010000002986d55601000000246a852801000000226d47fb010000001e3af7dc010000001c86e928010000001747364d0100000016c2ccd201000000115c47b4010000001b841cad0100000014c033340100000012ee5810010000000c9ee56001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,39],⟨[0],[1]⟩⟩,[(12412,.vote 3 4),(29404,.vote 4 5),(12034,.both 3 4),(8919,.nested 4 5),(4460,.successor 5),(10443,.late 1 7),(19853,.late 1 8),(2475,.slope 6 7)],0x10000001732cdd72100000016a01ab081000000152852f521000000152852f52100000015a7f271c1000000103aa43fe10000000e30295de10000000e30295de10000000cfe61f0c10000000fe1a298110000000929f668010000000e7f55437100000008b3d414610000000c4d4cae610000000686e8af8100000009a005c5e10000000454d16c010000000737f86d1100000002e32c84010000000a1b0d1cc10000000454b7c5c10000000737f86d1100000002e32c840100000002e333d341000000000000000,0x20000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated49 : group49.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group50 : List Query := [
  ⟨⟨[0,0,1,1,7,7,23,47],⟨[0],[1]⟩⟩,[(38637,.vote 3 4),(37474,.vote 4 5),(9205,.late 1 7),(12858,.late 1 8),(1827,.slope 6 7)],0x100000014f5640a0100000013a240d761000000127e29cd01000000127e29cd010000001006ef90010000001006ef90010000000d8fb553010000000d8fb553010000000b187b160100000009dcda4e0100000007e0f6c6010000000a133652010000000789dd690100000007e0f6c60100000005a7643a0100000004ee65d40100000003b2cc5f0100000003b2cc5f01000000027732ea0100000003b2e258010000000277419001000000000000000,0x8800000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,55],⟨[0],[1]⟩⟩,[(1304,.vote 1 2),(6474,.vote 3 4),(52544,.vote 4 5),(10491,.wait 3 4 3),(5238,.late 1 7),(17712,.late 1 8),(6237,.slope 6 7)],0x1000000118ccf8241000000110412ae610000000ff064e5410000000ff064e5410000000e8bf074410000000c334afd010000000a96e060010000000a96e0600100000009326bef010000000cc24aa8e100000006c635850100000009c76d4841000000046de8c3010000000956d15c9100000004359ab301000000088caff5e100000003d8e83b01000000066984129100000002909ad201000000066984129100000002909ad20100000002909ba341000000000000000,0x31000000010000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,63],⟨[0],[1]⟩⟩,[(32110,.vote 3 4),(44247,.vote 4 5),(6246,.late 1 7),(13680,.late 1 8),(3717,.slope 6 7)],0x100000012edbe410100000011bb7446c100000010b3a7df0100000010b3a7df010000000e79917d010000000e79917d010000000c3f7b1b010000000c3f7b1b010000000a0564b90100000008aaae2d8100000006bb0d13010000000b359ecd8100000006c172098100000006bb0d130100000004875ba78100000004742cc40100000003572193010000000357219301000000023a166201000000023a166201000000000000000,0x40000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,87],⟨[0],[1]⟩⟩,[(7807,.vote 3 4),(18576,.both 3 4),(8606,.successor 4),(18232,.wait 5 6 5),(46779,.late 1 8)],0x100000024969cd80100000022e836d0e100000020a3f9500100000020a3f950010000001dbe56af0100000019d3c58c0100000016ace09b0100000016ace09b0100000014d43182010000001b83a183010000001299861f0100000014d4256a010000000be9fbf00100000012997a070100000009af641f010000001d0e4d450100000012a444f50100000012a435d7010000000a74b742010000000b24b0a701000000047519820100000004750d6a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,95],⟨[0],[1]⟩⟩,[(29984,.vote 3 4),(10058,.vote 5 6),(19380,.wait 5 6 5),(40578,.late 1 8)],0x100000022078246e10000001f6de661410000001d54b10a010000001d54b10a0100000018ac02ffc10000001dfc2d658100000019733b3f8100000019733b3f81000000151e4b6301000000163387110100000012bfd0990100000010615818010000000ba46284010000000cb99e32010000000945e7ba0100000017bc3a268100000011428d7cc10000000d9ad672010000000911e44c0100000004bcf34b01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,119],⟨[0],[1]⟩⟩,[(57262,.vote 3 4),(92,.wait 3 4 3),(42645,.late 1 8)],0x10000002ad9d64401000000284cb650a1000000261862c901000000261862c90100000021569e9a4100000021512d3d010000001c8fb9c2010000001c8fb9c20100000017ce46470100000013219b6f010000001310553c010000001c93ba9b01000000130b1194010000000e5aa517810000000e4c3fed010000000e5aa517810000000e4c3fed010000000993aec00100000009882a9e010000000005c21101000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,127],⟨[0],[1]⟩⟩,[(10481,.height 0),(50502,.vote 3 4),(39016,.late 1 8)],0x1000000273e4f7801000000273e4f7f0100000022e20dc00100000022e20dc0010000001e85cc08010000001e85cc08010000001a298a50010000001a298a500100000015cd48980100000015cd489801000000117106e0010000001a298a5001000000117106e001000000117106e0010000000d14c52801000000117106e0010000000d14c528010000000d14c5280100000008b8837001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,1],⟨[0],[]⟩⟩,[(17093,.height 7),(23073,.vote 1 2),(43187,.vote 6 7),(4760,.wait 5 6 5),(10382,.nested 6 7),(1505,.slope 5 6)],0x100000011d50679f10000000f0d3793710000000d6e70b6f10000000d6e70b6f10000000b3a7ab2610000000fc5946e010000000b5efeab010000000b5efeab01000000093879f681000000093879f681000000071487594100000007803444010000000600279d810000000600279d8100000004801af70100000003c00d1881000000018001aa010000000a4d67b1810000000766d398810000000766d3988100000005fa74df6100000009058cf101000000061ef8d801000000061ef8d80100000004b874f88100000004b874f881000000035483304100000003002f460100000002402374810000000240237481000000018017a301000000018008d001000000000000000,0x300000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,2],⟨[0],[1]⟩⟩,[(36032,.vote 6 7),(8160,.wait 5 6 5),(19682,.nested 6 7),(32367,.late 1 8),(3758,.slope 5 6)],0x10000001beea637b10000001b7d25fc110000001943de38310000001803ebd0710000001517eaeda10000001821612cc10000001556846a01000000143cf6c70100000011419c9f8100000011419c9f810000000d2043cec10000000e2d2680010000000b5752bb810000000b5752bb8100000008817ef70100000007167d6c8100000002d5d76e010000000ebadc8d110000000dec8080310000000b2b78eca10000000b6a12690100000008c016558100000008c01655810000000609a93bc100000005aba036010000000440b828810000000440b8288100000002d5d01b0100000002d5c01c01000000000000000,0x400000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,3],⟨[0],[1]⟩⟩,[(7745,.wait 5 6 5),(44973,.nested 6 7),(47282,.late 1 8)],0x100000026c2aa8b610000002508ce710100000023d884318100000020e9f2cec10000001d69cf004100000020a67adde10000001d403d30810000001abce5250100000016ca9a5ca100000016ca9a5ca1000000102b65b901000000173775e101000000118aa03841000000118aa038410000000bddca8f8100000002ecfc71c100000000841f3e010000002185f79a810000001b595208410000001b2fc0388100000014fc2d03a100000014fc2d03a10000000e9f07ff0100000015ab1827010000001040521d410000001040521d410000000ad58c138100000001e4bdf5c1000000000000000,0x8,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated50 : group50.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group51 : List Query := [
  ⟨⟨[0,0,1,1,7,7,31,5],⟨[0],[1]⟩⟩,[(26461,.vote 6 7),(9114,.wait 5 6 5),(22627,.nested 6 7),(37197,.late 1 8),(4601,.slope 5 6)],0x1000000200bbb9e010000001d7837de410000001b8bc547210000001cfb9743e1000000183040d6110000001baba162a100000017327ec88100000018762d550100000013c494848100000013c49484810000000eff53008100000010485e0d010000000d06b378c10000000d06b378c100000009c508e48100000008243f61610000000341b3bc010000000ff4c853e10000000cca4bc4110000000d1038430100000009ff79508100000009ff79508100000006db11aa81000000068342d90100000004e27222c100000004e27222c10000000341a16c810000000341b22b81000000000000000,0x10000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,7],⟨[0],[1]⟩⟩,[(32592,.vote 6 7),(8565,.wait 5 6 5),(20741,.nested 6 7),(34106,.late 1 8),(3996,.slope 5 6)],0x10000001d12f39d510000001b0ffea6e1000000194c77f4a1000000194c77f4a100000016384b91210000001921149bc100000015514ccdc100000015514ccdc1000000122cdb28e1000000122cdb28e10000000dd1ea6d510000000eefc929010000000bf306f6410000000bf306f64100000008f644c3810000000777d5e07100000002fcc05e010000000bc3aa482100000009369a0ee100000009369a0ee1000000065a09825100000005f9880f01000000047b260b41000000047b260b4100000002fcc4078100000002fcb788c1000000000000000,0x800000,5⟩,
  ⟨⟨[0,0,1,1,7,7,31,9],⟨[0],[1]⟩⟩,[(48787,.vote 2 3),(13033,.vote 6 7),(2369,.wait 5 6 5),(11748,.nested 6 7),(19201,.late 1 8),(4863,.slope 5 6)],0x1000000101dfcc6610000000ef6d7b7010000000df8a473610000000ce652fe310000000a9f7118310000000dde2ba9f10000000b64cc1bf10000000b64cc1bf100000008f1c815d10000000849b99fd100000006720cfff100000007823ff28100000006a9db38010000000601ccc20100000004ff646a01000000042a3f353100000001aa76ce0100000007344c0181000000059027da81000000059027da8100000003f25f3b610000000247df8c81000000027fb2350100000001aa76ce0100000001aa888fc1000000000000000,0x30000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,11],⟨[0],[1]⟩⟩,[(4335,.vote 1 2),(64876,.vote 2 3),(92,.vote 4 5),(5813,.vote 6 7),(213,.wait 5 6 5),(7657,.nested 6 7),(12452,.late 1 8),(4562,.slope 5 6)],0x10000000ad233fe310000000958c2e93100000008b3e916b1000000077367bab10000000606c8f011000000085ab38f91000000068e8f3c3100000006210676b100000004f41c02d10000000486933d510000000358841eb100000004d315f2210000000449987f4100000003dc0fb9c1000000033730158100000002adedc47100000001125f420100000002ce41e88100000001bcfe502100000000aa960d01000000019baa5a41000000011271918100000001125ef4c1000000000000000,0xc8082006000000800000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,13],⟨[0],[1]⟩⟩,[(35908,.vote 1 2),(1718,.vote 5 6),(36691,.vote 6 7),(3334,.wait 5 6 5),(5584,.nested 6 7),(16764,.late 1 8)],0x10000001179f201a10000000e98a37b210000000dbab399a10000000dc59821510000000bcdba64e10000000fd5c978810000000c168b10810000000c666c48810000000a67cef7c10000000a0a9d8bc10000000892a8332100000008bc937a01000000077840220100000007285eea0100000005d013440100000004210f4d01000000027fb988010000000398fbf14100000002da3b64810000000253585f210000000138f04e0100000000d0a0340100000000d0aae281000000000000000,0x60000800c000200c0000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,31,15],⟨[0],[1]⟩⟩,[(34202,.vote 1 2),(6307,.vote 5 6),(46242,.vote 6 7),(161,.wait 5 6 5),(269,.nested 6 7),(12819,.late 1 8)],0x10000000ed5b5bb510000000ca1e90e310000000bf83369510000000bf83369510000000a7ca931910000000d8a33aec10000000aacb15cc10000000aacb15cc100000009404b5d61000000093bce12a100000007e1d34fc100000008799890a10000000712556f41000000070e7c53c100000005a642eb8100000002e2451f8100000002ce1de4010000000023257681000000001e21e4c1000000000f0ab541000000000a072381000000000a139dc1000000000000000,0x1c1211810100300280203812303030070a420400800e058c1818038054010014000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated51 : group51.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [0,0,1,1,7,7,23,31,39,159,0,0,0] [0,0,1,1,7,7,31,23,0,0,0,0,0] 10 .many := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated4) (Vetted.join (Vetted.all validated5) (Vetted.all validated6))) (Vetted.join (Vetted.all validated7) (Vetted.join (Vetted.all validated8) (Vetted.all validated9)))) (Vetted.join (Vetted.join (Vetted.all validated10) (Vetted.join (Vetted.all validated11) (Vetted.all validated12))) (Vetted.join (Vetted.all validated13) (Vetted.join (Vetted.all validated14) (Vetted.all validated15))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated16) (Vetted.join (Vetted.all validated17) (Vetted.all validated18))) (Vetted.join (Vetted.all validated19) (Vetted.join (Vetted.all validated20) (Vetted.all validated21)))) (Vetted.join (Vetted.join (Vetted.all validated22) (Vetted.join (Vetted.all validated23) (Vetted.all validated24))) (Vetted.join (Vetted.all validated25) (Vetted.join (Vetted.all validated26) (Vetted.all validated27)))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated28) (Vetted.join (Vetted.all validated29) (Vetted.all validated30))) (Vetted.join (Vetted.all validated31) (Vetted.join (Vetted.all validated32) (Vetted.all validated33)))) (Vetted.join (Vetted.join (Vetted.all validated34) (Vetted.join (Vetted.all validated35) (Vetted.all validated36))) (Vetted.join (Vetted.all validated37) (Vetted.join (Vetted.all validated38) (Vetted.all validated39))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated40) (Vetted.join (Vetted.all validated41) (Vetted.all validated42))) (Vetted.join (Vetted.all validated43) (Vetted.join (Vetted.all validated44) (Vetted.all validated45)))) (Vetted.join (Vetted.join (Vetted.all validated46) (Vetted.join (Vetted.all validated47) (Vetted.all validated48))) (Vetted.join (Vetted.all validated49) (Vetted.join (Vetted.all validated50) (Vetted.all validated51)))))))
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
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H3_R1_H4_R1.H4 := by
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
