import OMAReductions.R_wp_1_3_2_3_conjecture_R4_H3_R1_H3_R1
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
def tree0 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,7,3,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,3,35],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,3,39],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,3,43],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,3,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,3,55],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,3,63],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,0,1,1,7,5,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,5,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,5,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,5,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,5,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,5,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,5,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,5,9],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,5,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,5,13],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,5,15],true⟩ [⟨[],[0]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.split [.reserve,.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [0,0,1,1,7,3,31,31,95,191,0,0,0] [0,0,1,1,7,5,15,15,0,0,0,0,0] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,0,1,1,7,3,31],⟨[],[0]⟩⟩,[(12394,.height 7),(6293,.vote 4 5),(50785,.vote 5 6),(29199,.vote 6 7),(1328,.wait 6 7 6)],0x10000000e30d2c9b10000000cc11a1c810000000cf13b3f010000000b92333b010000000b89e269010000000a86102a810000000ad53f0b010000000977ff34010000000970de80010000000811d67c0100000006821eda010000000545850c0100000006e30c55010000000600782e8100000004f267380100000003b5cd6a0100000003b5cd6a010000000279339c0100000000531dd401000000000000000,0xc8000000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,3,35],⟨[],[0]⟩⟩,[(36874,.height 7),(9061,.gap 4 6),(40784,.nested 5 6),(13281,.successor 6)],0x10000001dc74a800100000019385ecf810000001a883627010000001908eb980100000013c98e3a01000000124a43ab01000000131335518100000013e6fed9010000000ea7a17b010000000e2b93ab0100000004ccf3d10100000002b4bd4f0100000022e071270100000019e61024810000001ccd04ad0100000014d5e06981000000091f98990100000005460096010000001627d5bf010000000f720c54010000001117a604010000000b651958010000000206797e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,3,39],⟨[],[0]⟩⟩,[(28306,.height 4),(3170,.height 5),(38360,.height 7),(20109,.nested 5 6),(10054,.successor 6)],0x1000000356b06bb710000002d9d009771000000315a3acb010000002b3baf06c1000000274ce6d20100000022cc20a6e10000001e00f44f710000001bd68d56c1000000180b99bd810000001516e54f410000001516dfd101000000097d775c01000000252ba9c0110000001c789784410000001624e9c2a10000000fd13941e10000000fd134ae010000000653aeac010000000fd13941e10000000653b255810000000653aeac01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,3,43],⟨[],[0]⟩⟩,[(24356,.height 5),(51973,.height 7),(15781,.nested 5 6),(7890,.successor 6)],0x10000004090208fc100000037cfe6f121000000387934ec0100000031440696c10000002e9eceab410000002769a056010000003176c0a1d10000002ab271f841000000280d36ff8100000020d808aa4100000013b4d3d4810000000ec79df5010000002ab285804100000020d819c14100000020d81617c100000018a211f1610000000ec7ac9b0100000009da7312010000000ec79c204100000009da681581000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,3,47],⟨[],[0]⟩⟩,[(25517,.height 5),(51883,.height 7),(15066,.nested 5 6),(7533,.successor 6)],0x1000000412e6a698100000038521a8bc100000038f3be8d0100000031909807810000002f0a08028100000027a6e17d0100000032486b0ce10000002b9df0b681000000286e32e101000000210b0c5b8100000013d37468010000000ede974e010000002b9df0b681000000210b0c5b8100000022b1fee4c100000018c8485a410000000ede974e0100000009e9ba340100000009e9b2e101000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,3,55],⟨[],[0]⟩⟩,[(7347,.height 4),(64218,.height 7),(28435,.gap 4 6)],0x100000035b563c0010000002db5e6090100000032585610010000002a58d8590100000028c214448100000024c251bf810000001db6ea9b010000001a59dceb0100000018c318d68100000014c35651810000001ee5b05f010000000f2ccfb801000000301631e981000000264fee14010000001cb52ab8010000001587e00a010000001bf08eb0010000000e5a955c0100000007ff766401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,3,63],⟨[],[0]⟩⟩,[(68450,.height 7),(31550,.vote 5 6)],0x100000043c6497c210000003be55dcc010000003c99e59e0100000034f386d8010000003330334b010000002b89d48501000000343eff06010000002d4d2812010000002b89d4850100000023e375bf010000001e997b180100000016f31c5201000000263fd9de010000001e997b18010000001e997b180100000016f31c520100000016f31c52010000000f4cbd8c01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,5,0],⟨[],[0]⟩⟩,[(33862,.height 7),(6792,.gap 4 6),(27252,.nested 5 6),(32095,.nested 6 7)],0x10000001d00c5e1e10000001872e623210000001811702fa1000000136313ca6100000014e8eb98610000000f77a34c2100000012fa5c3c010000000eacdbfb410000001032b3c9410000000b83bd9501000000049512b3a10000000225d12c8100000010994e44010000000bd5d2c4010000000c6898020100000008676e9a01000000024edbc40100000000651bca010000001b073aefe100000016abe91621000000164a7322a100000011cea4a26100000013547c70610000000e15c209210000001165ed14010000000d4afab8410000000ed0d286410000000a546a370100000003984d3aa1000000015b9998810000000f376d01010000000aa67f66010000000b6bd28901000000079d3706010000000184a43001000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,5,0],⟨[0],[]⟩⟩,[(19250,.height 6),(14147,.vote 1 2),(8682,.vote 4 5),(25349,.vote 5 6),(3929,.both 1 2),(4255,.both 3 4),(9707,.nested 4 5),(12870,.nested 5 6),(1812,.slope 3 4)],0x1000000108231d5c10000000ebd4045e10000000cbc11efe10000000f6aa6b5210000000b9d7a5b910000000d107830d10000000944fa18910000000b91799d11000000088e6d66e100000007215998b100000004473a6b0100000008e82649b100000005e9211ee100000005c58650910000000390a149110000000390a5dcf1000000016d1108010000000b0087aef10000000960dcadc1000000085273a1e10000000707cdcfe100000009b6629521000000069fbebf9100000006a5ab8cd100000004473e7c910000000693be011100000004473a4ee10000000390af04b1000000016d185b01000000056f198421000000030f01dc110000000303011d91000000016d0998e1000000016d0d4261000000000000000,0x314800000,5⟩,
  ⟨⟨[0,0,1,1,7,5,1],⟨[],[0]⟩⟩,[(6682,.height 4),(30552,.height 7),(3045,.vote 5 6),(15093,.vote 5 7),(8642,.both 2 3),(4435,.both 4 5),(12442,.nested 5 6),(19108,.nested 6 7)],0x10000001f18b2c7f10000001bdd536a51000000182aa61c81000000159ccb95910000001acb821b1100000013b1b09ea1000000149fc2e6910000000e9422a1a10000001336ea6de10000000d4cb8fe510000000b8290af510000000665017c810000001288ad55310000000cca0b1ef10000000c3b78973100000007ac766de1000000066500fb91000000028ed4b8010000001087d724210000000c0532f3c100000011d79997110000000c053276a10000000b8945942100000006e7a479a10000000b8a6c45e100000006e7a532510000000664eeac11000000028ec612010000000adc2f2d310000000664f752f100000005d664cb31000000028eccfde1000000028ec5aae1000000000000000,0x8,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,0,1,1,7,5,2],⟨[],[0]⟩⟩,[(21588,.height 7),(25142,.vote 5 6),(20765,.vote 6 7),(6385,.both 4 5),(10217,.nested 5 6),(15903,.both 6 7)],0x100000013458549f100000010d24aad71000000113ab4c1c10000000ebd0db2610000000f67916e210000000d05d657b10000000c43d0c6a10000000a8dc1cc710000000b1fe991f100000009314cd30100000007a90298f100000004989a21210000000896da95f100000006e4ff73b100000004ff111da100000003d492f0e100000003d47c0d8100000001882e7e610000000a55e38911000000089c53b8e100000007a9339d6100000005311f12210000000498c157e100000003d48e5d0100000001883d246100000003d49ac2710000000188470f21000000018834bfa1000000000000000,0x64000000,5⟩,
  ⟨⟨[0,0,1,1,7,5,3],⟨[],[0]⟩⟩,[(20520,.height 7),(4853,.vote 2 3),(23764,.vote 5 6),(19966,.vote 6 7),(6069,.both 4 5),(9711,.nested 5 6),(15116,.both 6 7)],0x100000012e049ec4100000010c25e85510000001020f77ee10000000e026f0cb10000000ea480eaf10000000c60f11af10000000c78ccab310000000a082471d10000000a930f305100000008bceaa821000000074809e641000000045e6f8081000000082a055cc1000000068da3c26100000004bfc1ad1100000003a409f1a100000003a3fc36010000000174caf381000000082f433eb100000007482ac6b100000004ef5e1d91000000045e89cda100000003a40e85810000000174d9998100000003a40ac6f10000000174d69aa10000000174cb9e21000000000000000,0xc8000000,5⟩,
  ⟨⟨[0,0,1,1,7,5,5],⟨[],[0]⟩⟩,[(10426,.height 4),(25439,.height 7),(23046,.vote 2 3),(1530,.vote 6 7),(16204,.both 2 3),(8341,.nested 5 6),(15013,.nested 6 7)],0x100000018085c970100000014d8bc8121000000104d8b9a410000000e3d1d3d0100000019e591ab010000001091ac87c10000000fcbe21c810000000993f41b8100000012a55f38610000000abe3ad6810000000abe35584100000006150edf610000001263c95d410000000a7ca23c410000000c4dde798100000005d37819e100000005d37386010000000254949c010000001263b623610000000a7c91c1810000000c4dcdfec100000005d36a5e4100000005d365ca610000000254899f810000000c4dde798100000005d37819e100000007623de3c100000002549845810000000254949c01000000000000000,0x8000,4⟩,
  ⟨⟨[0,0,1,1,7,5,7],⟨[],[0]⟩⟩,[(21267,.height 7),(10640,.vote 2 3),(17676,.vote 5 6),(9520,.vote 6 7),(8876,.both 2 3),(6290,.both 4 5),(10065,.nested 5 6),(15666,.both 6 7)],0x100000010fdca23e10000000f1d4cef110000000c949610410000000b51f7fba100000011a90a10810000000cd44930010000000bf0d115e1000000084d2a90e10000000d16cfb7a1000000090e557501000000078be1cac100000004872291c10000000adb941ed100000006cac957e1000000070d505f0100000003c6068a0100000003c5efa6a1000000018260db41000000078bf630a1000000048732e34100000003c5efa6a1000000018260db4100000003c6040c810000000182712cc100000001825edd41000000000000000,0x500000,4⟩,
  ⟨⟨[0,0,1,1,7,5,9],⟨[],[0]⟩⟩,[(20279,.height 6),(11266,.height 7),(37761,.vote 2 3),(5040,.vote 5 6),(6914,.vote 6 7),(9728,.both 2 3),(9013,.nested 5 6)],0x10000001985d80e21000000169cd34f21000000124fe958210000000ff42dbd21000000150ea468c10000000eb1dccde1000000134d1213210000000e414528e100000013aade8c410000000d55efe54100000008d0428a01000000077454b7010000000daa7b14410000000864d726410000000b1dfdbec1000000064ba1d1e100000003c6f7f2010000000284a54c010000000bfe1e5d210000000723eb33210000000c3e61dec10000000723ece9e10000000284a54c01000000061c8b30410000000284a8f581000000000000000,0x2800000,4⟩,
  ⟨⟨[0,0,1,1,7,5,11],⟨[],[0]⟩⟩,[(15074,.height 6),(8375,.height 7),(41469,.vote 2 3),(10418,.vote 5 6),(10734,.vote 6 7),(7231,.both 2 3),(6700,.nested 5 6)],0x1000000141750fb110000001274eecba10000000ebb2470b10000000cfa58ece100000010b5ccdf610000000c0abce8810000001090a596510000000c0abc97e10000000fc6308a610000000b1b209381000000068d37ad01000000059d9b58010000000a28ab2b61000000063d678c01000000084972816100000004ae0da90100000002ced4ff0100000001df38aa01000000059d8c6161000000059d8cb20100000001df2a040100000001df38aa01000000000000000,0x200088000,5⟩,
  ⟨⟨[0,0,1,1,7,5,13],⟨[],[0]⟩⟩,[(25256,.height 6),(14031,.height 7),(21245,.vote 2 3),(2987,.vote 5 6),(25256,.both 2 3),(11225,.nested 5 6)],0x10000001b0c629a410000001a1a48aec100000011da254f41000000107dd342c10000001d2b190e4100000011bfeffc6100000017125248010000000d75dcdc010000001a84fedb410000000e9d14acc10000000a74336c0100000007d7269101000000142c4594410000000a7438ea4100000011862b614100000007d72b24e100000004b44a57010000000322dc3a01000000123116434100000008575b4e610000000322dc3a010000000ac3b0e6410000000322dfe381000000000000000,0x50000,4⟩,
  ⟨⟨[0,0,1,1,7,5,15],⟨[],[0]⟩⟩,[(19108,.height 6),(10616,.height 7),(30830,.vote 2 3),(8459,.vote 5 6),(3387,.vote 6 7),(19108,.both 2 3),(8493,.nested 5 6)],0x100000015955777e100000014de28cba10000000ea0287d610000000d989cfea100000017743ef4010000000e77f495e100000013100cee010000000bca8121010000001524bbcc210000000ca9d8b8410000000849a88801000000067fe9ea010000000f4349d0c100000007e8dcde410000000ce3d6eb2100000005eea61be1000000038f2db801000000025f73d001000000071e41cd81000000025f652a01000000025f777981000000000000000,0x200000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [0,0,1,1,7,3,31,31,95,191,0,0,0] [0,0,1,1,7,5,15,15,0,0,0,0,0] 12 .minima := by
  have v := (Vetted.join (Vetted.all validated1) (Vetted.all validated2))
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .split [.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [0,0,1,1,7,3,31,31,95,191,0,0,0] [0,0,1,1,7,5,15,15,0,0,0,0,0] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [0,0,1,1,7,3,31,31,95,191,0,0,0] [0,0,1,1,7,5,15,15,0,0,0,0,0] 10 .one := by
  have v := Vetted.nil
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .split [.split [.reserve,.reserve,.reserve,.split [.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,7,3,31,31,95,191],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,95,223],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,95,255],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,95,351],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,95,383],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,95,479],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,95,511],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,3,31,31,127,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,127,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,127,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,127,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,127,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,127,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,127,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,127,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,127,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,127,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,127,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,127,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,127,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,127,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,127,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,127,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,127,95],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[5]⟩,⟨[0,1,2,3,5],[7]⟩,⟨[0,1,2,3,5,7],[9]⟩,⟨[0,1,2,3,5,7,9],[23]⟩,⟨[0,1,2,3,5,7,9,23],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,127,127],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,127,159],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,127,191],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,127,223],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,127,255],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,127,383],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,127,511],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,7,3,31,31,159],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,191],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,223],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,255],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,7,3,31,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,63],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,7,3,31,95,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,95,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,95,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,95,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,95,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,95,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,95,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,95,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,95,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,95,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,95,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,95,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,95,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,95,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,95,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,95,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,95,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,95,127],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,95,223],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,31,95,255],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,7,3,31,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,7,3,35],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,43],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,3,63],false⟩ [⟨[0,1],[]⟩]],.split [.split [.leaf ⟨[0,0,1,1,7,5,2,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,2,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,2,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,2,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,2,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,2,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,2,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,2,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,2,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,2,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,2,37],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,2,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,2,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,2,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,2,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,2,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,2,66],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,2,67],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,2,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,2,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,2,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,2,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,2,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,2,103],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,2,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,2,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,2,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,5,3,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,3,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,3,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,3,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,3,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,3,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,3,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,3,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,3,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,3,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,3,37],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,3,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,3,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,3,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,3,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,3,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,3,67],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,3,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,3,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,3,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,3,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,3,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,3,103],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,3,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,3,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,3,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,7,5,5],false⟩ [⟨[0,1],[]⟩],.split [.leaf ⟨[0,0,1,1,7,5,7,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,7,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,7,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,7,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,7,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,7,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,7,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,7,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,7,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,7,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,7,37],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,7,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,7,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,7,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,7,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,7,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,7,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,7,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,7,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,7,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,7,103],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,7,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,7,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,7,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,5,9,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,9,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,9,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,9,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,9,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,9,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,9,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,9,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,9,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,9,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,9,37],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,9,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,9,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,9,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,9,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,9,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,9,73],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,9,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,9,77],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,9,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,9,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,9,109],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,9,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,9,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,5,11,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,11,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,11,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,11,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,11,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,11,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,11,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,11,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,11,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,5,11,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,5,11,37],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,11,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,11,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,11,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,11,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,11,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,11,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,11,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,11,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,11,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,11,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,5,13,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,13,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,13,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,13,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,13,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,13,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,13,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,13,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,13,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,13,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,13,37],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,13,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,13,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,13,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,13,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,13,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,13,77],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,13,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,13,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,13,109],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,13,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,13,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,5,15,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,15,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,15,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,15,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,15,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,15,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,15,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,15,15],false⟩ [⟨[0,1],[]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,7,3,31,31,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,127],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,159],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,191],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,223],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,3,31,31,255],true⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,1,7,3,31,35],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,3,31,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,3,31,43],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,3,31,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,3,31,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,3,31,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,3,31,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,3,31,127],true⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,1,7,3,35],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,3,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,3,43],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,3,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,3,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,3,63],true⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,1,7,5,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,5,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,15],true⟩ [⟨[0],[1]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [0,0,1,1,7,3,31,31,95,191,0,0,0] [0,0,1,1,7,5,15,15,0,0,0,0,0] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,0,1,1,7,3,31,31,95,191],⟨[0,1],[]⟩⟩,[(386,.height 8),(4112,.height 9),(41717,.vote 4 5),(30942,.vote 5 6),(21379,.vote 6 7),(1463,.slope 8 9)],0x100000005a0c85501000000052017ff01000000052017ff01000000049f67a901000000052017ff01000000049f67a901000000049f67a901000000041eb75301000000039e06fd01000000031d56a701000000039e06fd01000000031d56a701000000031d56a701000000029ca65101000000029ca65101000000021bf5fb01000000019b45a501000000011a954f01000000014f7bca0100000000cecb7401000000011a954f010000000099e4f901000000012f276c0100000000e35d910100000000e35d9101000000009793b601000000009eb371010000000069ccf601000000000000000,0x1c120000000c2630d001000020c8800040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,95,223],⟨[0,1],[]⟩⟩,[(1157,.height 8),(2826,.height 9),(7708,.vote 3 4),(43344,.vote 4 5),(28935,.vote 5 6),(14972,.vote 6 7),(1058,.wait 5 6 5)],0x100000005ac8dd381000000053d705241000000053214e34100000004c8a5198100000004c18bf4210000000453d9e0c1000000044e2c294100000003df0ea8010000000349278d8100000002f5783681000000035a9f21010000000306efca0100000002b3407301000000025f911c01000000025f911c01000000020be1c50100000002461964a1000000018bc3eb01000000023be3ab0100000001524d398100000001b930bc41000000011ce2e881000000018bc9334100000000f28eba01000000011ce74f6100000000a1b47c0100000000a58701e10000000042343e01000000004237c381000000000000000,0xc28104100000a0a40d20400000048309000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,95,255],⟨[0,1],[]⟩⟩,[(549,.height 8),(2575,.height 9),(8988,.vote 3 4),(41488,.vote 4 5),(28962,.vote 5 6),(17193,.vote 6 7),(246,.slope 8 9)],0x1000000049437e401000000043ad70801000000043ad7080100000003e1762c0100000003e1762c0100000003881550010000000388155001000000032eb4740100000002d5539801000000027bf2bc01000000032eb4740100000002d5539801000000027bf2bc01000000022291e001000000022291e00100000001c9310401000000016fd0280100000001166f4c0100000001c931040100000001166f4c0100000001166f4c0100000000bd0e7001000000010a886c0100000000c7e6510100000000c7e651010000000085443601000000002d7d8201000000000000000,0xc240048888000702098a450020080000408800180040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,0,1,1,7,3,31,31,95,351],⟨[0,1],[]⟩⟩,[(5005,.height 9),(38536,.vote 4 5),(28029,.vote 5 6),(13074,.vote 6 7),(5793,.vote 7 8),(2390,.wait 5 6 5),(2435,.successor 6),(2435,.both 7 8),(2302,.successor 8)],0x100000006ae55b81100000006258df6510000000618ba0bd1000000058ff24a110000000740abd3c100000006bb190ca100000006ae45222100000006257d60610000000464baf19100000004fa4607e100000003cf2543110000000384546e110000000384546e110000000339839911000000033983991100000003397c128100000003397f8161000000020e47cba100000002590653f1000000012dcefb7100000001f61f917100000000e30545e100000002a8bc8811000000017c4cac91000000017c5082a1000000009aaaba010000000175f25e310000000095929ce1000000009595ae81000000000000000,0x14010400010505b1103000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,95,383],⟨[0,1],[]⟩⟩,[(4791,.height 9),(39446,.vote 4 5),(34795,.vote 5 6),(12146,.vote 6 7),(3238,.vote 7 8),(999,.successor 6),(2792,.both 7 8),(1793,.successor 8)],0x1000000074c7d9f8100000006c36b4a8100000006c36b4a81000000063a58f581000000072ac7070100000006a1b4b20100000006a1b4b2010000000618a25d010000000528344b8100000005067db3010000000528344b81000000049f21f681000000049f21f68100000004160fa18100000004160fa18100000003af71360100000002ae2b81c1000000025864b9010000000202a59981000000015719958100000001571be9c10000000101552101000000023bc1678100000001accf9c41000000010152060100000000ab8c040100000000ab807901000000000000000,0x1110100000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,95,479],⟨[0,1],[]⟩⟩,[(5045,.height 9),(7192,.vote 3 4),(48643,.vote 4 5),(31787,.vote 5 6),(4923,.vote 6 7),(2409,.wait 5 6 5)],0x1000000076738a64100000006dd58fa2100000006c37ceea100000006468b4841000000063661c11100000005afbd966100000005a2cf90a10000000518efe4810000000436bf24c100000003eb5480c100000003eb63ad01000000039ff9090100000003548e6501000000030923c101000000030923c10100000002bdb91d0100000003b5766fd100000002415abc0100000002e51e09c100000001b782a60100000002f36700a100000001b1040d0100000002f36700a100000001b1040d0100000002255058310000000120ad5e010000000096c61bc1000000000000000,0x3000200c0000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,0,1,1,7,3,31,31,95,511],⟨[0,1],[]⟩⟩,[(5912,.height 9),(49312,.vote 4 5),(42700,.vote 5 6),(2076,.vote 6 7)],0x100000008291e7401000000077ff9ac01000000077ff9ac0100000006d6d4e401000000077ff9ac0100000006d6d4e40100000006d6d4e401000000062db01c0100000005848b540100000004db668c0100000005848b540100000004db668c0100000004db668c01000000043241c401000000043241c40100000003891cfc01000000034db7e80100000002a493200100000003f6dcb00100000002a493200100000002a493200100000001fb6e580100000002a493200100000001fb6e580100000001fb6e58010000000152499001000000000000000,0x4000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,127,2],⟨[0,1],[]⟩⟩,[(26291,.height 9),(48065,.vote 8 9),(6901,.wait 7 8 7),(15980,.nested 8 9),(2763,.slope 7 8)],0x10000001ecd3ddd810000001b6ac093810000001a5b9229b100000018010e70410000001a47c2360100000018010e7041000000171152cd1100000014936e051100000014936e0511000000112ff852510000001829e494c100000014c7674ac100000014c7674ac10000001164ea00c10000001164ea00c10000000e14f1c8210000000e14f1c8210000000ac065e6710000000b860032010000000938002801000000093800280100000006ea001e0100000005c305d7f1000000024e000a01000000121374c3610000000fd7f77e610000000d9c7a39610000000d9c7a39610000000b5b6ddd110000000b5b6ddd11000000091ef82f510000000dcae467c10000000b8f6722c10000000b8f6722c10000000953e9ddc10000000953e9ddc1000000072af1aa21000000072af1aa2100000004fd65cd71000000049c0014010000000375000f010000000375000f01000000024e000a01000000024e04a2c1000000000000000,0x6000000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,127,3],⟨[0,1],[]⟩⟩,[(25139,.height 9),(50395,.vote 8 9),(7189,.wait 7 8 7),(15263,.nested 8 9),(2013,.slope 7 8)],0x10000001cb87d9bc10000001a566d76010000001952849711000000171284be81000000193f7138a1000000171284be81000000162c93ec8100000013ca83c6c100000013ca83c6c1000000108d1a33c1000000173d0ee8c10000001400a7fc810000001400a7fc8100000010c441104100000010c44110410000000d9b2511610000000d9b2511610000000a79a474910000000b09a1d10100000008d4805ac100000008d4805ac1000000069f5ee4810000000584cbee7100000002351bf8010000000f26d587a10000000d04fc97610000000d04fc97610000000ae323a7210000000ae323a72100000008d3384fc10000000d4e110cc10000000b2c381c810000000b2c381c81000000090a5f2c41000000090a5f2c4100000006fbd1296100000006fbd1296100000004f4de8891000000046a4de901000000034fba6ec1000000034fba6ec1000000023526f481000000023520c6c1000000000000000,0x300000000000000000000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,0,1,1,7,3,31,31,127,5],⟨[0,1],[]⟩⟩,[(18373,.height 9),(28775,.vote 4 5),(34808,.vote 8 9),(3510,.wait 7 8 7),(11205,.nested 8 9),(3329,.slope 7 8)],0x10000001533c4944100000013261cb54100000013e11da201000000118350cb410000001318c136a100000010e306dbc1000000118350cb410000000f2583f4810000000e134f5c610000000bc04f1a710000000fafd3aae10000000e0d07c0e10000000d6cbdd1610000000baf3aea210000000baf3aea21000000095ad97ca1000000095ad97ca100000006f3a13ca10000000802b2070100000006688f854100000006688f854100000004ce6d03810000000401685ba1000000019a2800010000000b1141a201000000098088cb41000000098088cb4100000007efcff48100000007aaae7d410000000624c31a7100000007a466e1c10000000613ae0b010000000613ae0b01000000048c609d81000000048c609d8100000002f23c5d8100000003343a070100000002672b854100000002672b8541000000019a1d0381000000019a2b7c81000000000000000,0xc00000000000000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,127,7],⟨[0,1],[]⟩⟩,[(17298,.height 9),(31638,.vote 4 5),(34071,.vote 8 9),(3251,.wait 7 8 7),(10551,.nested 8 9),(3191,.slope 7 8)],0x100000013f5abc2a10000001206c56ca10000001206c56ca1000000107c7e5da100000011d475c9210000000fe58f73210000000fe58f73210000000e422092610000000d37c87bd10000000b090ca8110000000ebc3e8f110000000d31f780110000000c9b0895910000000af799b4d10000000af799b4d100000008c5f5633100000008c5f563310000000682de1e51000000078a4db70100000006083e89c100000006083e89c100000004862f5c8100000003c5297d91000000018211020100000008f22953a10000000778d40961000000072f84a88100000005c1d155c10000000729b3acc100000005b05e628100000005b05e6281000000043fc291e1000000043fc291e100000002bdb3ce0100000003041ab10100000002431404c100000002431404c100000001820d58810000000182102f41000000000000000,0xc00000000000000000000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,127,9],⟨[0,1],[]⟩⟩,[(14955,.height 9),(38535,.vote 4 5),(22603,.vote 8 9),(9144,.nested 2 3),(2045,.wait 7 8 7),(9144,.nested 8 9),(3574,.slope 7 8)],0x10000000da9c71cb10000000c3f5095b100000009b148f1b1000000090b07e8b10000001357e91e6100000010c7225a610000000e391ab6610000000c4bd5db6100000007be85d6b1000000090b0549710000000af2ce83b100000007bbc6b6b10000000d7b57e7b100000009000b68b1000000067203c4b10000000718437e110000000718437e11000000052581b2b1000000067e8a5a010000000532084801000000053208480100000003e5863601000000033f41e5f1000000014c8212010000000c331dbb610000000a4898006100000007ba905c6100000006738c8a61000000047f3eb2410000000849504781000000047444d1810000000332bdefe10000000332bdefe100000001e63d2d81000000029904240100000001f2c31b0100000001f2c31b01000000014c821201000000014c7f72c1000000000000000,0x600000002000000000000000000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,0,1,1,7,3,31,31,127,11],⟨[0,1],[]⟩⟩,[(14264,.height 9),(48169,.vote 4 5),(23442,.vote 8 9),(1482,.wait 7 8 7),(8735,.nested 8 9),(3909,.slope 7 8)],0x10000000ff1e509e10000000e59cc61e10000000e59cc61e10000000cc1b3b9e10000000ec65e85e10000000d8bfd42c10000000d0f08bc410000000bb56a578100000009918269e1000000085204f9e10000000b3bc7b921000000098471ef810000000a20a397a1000000084a10ac6100000007cd1c25e1000000067777e7e1000000067777e7e1000000049cead5e1000000062db76f0100000004f16160c100000004f16160c100000003b50b52810000000317008ce1000000013c5f3601000000075e2134c10000000625bde48100000003feb40881000000052f230b4100000003f6bfbb0100000002c256918100000002c25691810000000185f91a81000000027899cd0100000001da7359c100000001da7359c1000000013c4ce681000000013c6e0781000000000000000,0x300000000010000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,127,13],⟨[0,1],[]⟩⟩,[(13177,.height 9),(54968,.vote 4 5),(18754,.vote 8 9),(812,.wait 7 8 7),(8086,.nested 8 9),(4204,.slope 7 8)],0x10000000e5ffb5bc10000000ce6fc20c10000000ce6fc20c10000000b6dfce5c10000000d8dc201810000000bf7d7d2410000000c6b83a3410000000ab8ae7fc1000000087bfe6fc100000007530438c100000009f389c3c10000000870e6e201000000088dd1d641000000074ea883c100000006dafcb2c1000000059e013ac1000000059e013ac100000003e8fe3cc100000005b09aa001000000048d47c481000000048d47c4810000000369f4e90100000002d85b54c100000001234f320100000006baf364810000000599c5da0100000003576ac50100000003530f100100000002340f600100000002340f60010000000110b3fb010000000246ad0a0100000001b501c78100000001b501c78100000001235685010000000123604501000000000000000,0x1800100080000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,0,1,1,7,3,31,31,127,15],⟨[0,1],[]⟩⟩,[(13090,.height 9),(55343,.vote 4 5),(18550,.vote 8 9),(773,.wait 7 8 7),(8033,.nested 8 9),(4212,.slope 7 8)],0x10000000e423c1e710000000ccbba18710000000ccbba18710000000b553812710000000d548edab10000000bde0cd4b10000000bde0cd4b10000000aa0ffab710000000868340671000000074111e5f100000009dd540231000000085d3e82110000000879f8f071000000073cebc73100000006ca020db1000000058f07f3d1000000058f07f3d100000003dcfe01b100000005a6bbc5010000000485641d410000000485641d4100000003640c758100000002d372297100000001215d2601000000058adaa4c1000000034c4a0541000000034823e681000000022aeea621000000022aeea62100000001099347010000000242a4530100000001b1fb3e4100000001b1fb3e41000000012152298100000001216494c1000000000000000,0x30002001000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,0,1,1,7,3,31,31,127,23],⟨[0,1],[]⟩⟩,[(9895,.height 9),(59586,.vote 4 5),(381,.vote 6 7),(20267,.vote 8 9),(255,.wait 7 8 7),(6082,.nested 8 9),(3535,.slope 7 8)],0x10000000adaf699d100000009bfdd74d100000009bfdd74d100000008ac04641100000009b15d4c5100000008964427510000000896442751000000077b2b0251000000068aa8c1510000000544f8b85100000007314bd791000000061d72c6d10000000607b28a1100000004ec99651100000005439a581100000003fdafe9b100000003fdafe9b100000002b6671b110000000442d9d0010000000368aefb810000000368aefb81000000028e8427010000000221850ed100000000da2e7e010000000321eb6bc1000000024952a1c10000000247f44181000000016f211221000000016f2112210000000094ef828100000001b44e560100000001473ac08100000001473ac08100000000da272b0100000000da3bf441000000000000000,0x30000c006000000000030002001000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,127,31],⟨[0,1],[]⟩⟩,[(8402,.height 9),(58519,.vote 4 5),(5495,.vote 6 7),(19728,.vote 8 9),(1595,.wait 7 8 7),(4881,.nested 8 9),(1381,.slope 7 8)],0x100000009f1cf391100000009016d231100000009016d231100000008110b0d110000000935aeaf9100000008454c999100000008454c99910000000754ea8391000000063046e111000000057426579100000007068830d10000000616261ad10000000616261ad10000000525c404d10000000525c404d1000000045c931831000000045c9318310000000344ffd8d100000003c21381010000000303ecea410000000303ecea410000000245c6538100000001db67151100000000c979260100000002b8a647c10000000205cf9b610000000205cf9b610000000152f8ef010000000165a80f01000000010c3e0b41000000010c3e0b4100000000b2d4078100000000b2d95141000000000000000,0x300006010403000401000006000300300000030000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,0,1,1,7,3,31,31,127,35],⟨[0,1],[]⟩⟩,[(1586,.height 7),(18948,.height 9),(57122,.vote 4 5),(4982,.nested 4 5),(11172,.nested 8 9),(6190,.slope 7 8)],0x100000012f5a2c30100000010cdc99181000000107aa42b010000000e40f9d14100000010b017a3c10000000e9a0f9a810000000e52caf9810000000c2af1c8010000000a40900551000000082f97310100000011126a7f510000000df53efa010000000e6025eb810000000b5bf9d56100000009cb17cbc1000000078c66d3010000000619acd181000000053b2c5e81000000058fc3e30100000005cb0ca501000000045852a38100000004584b508100000004585da00100000001bcf240010000000b4241aa8100000008b5793d41000000090e8f0681000000069f788701000000053b216201000000037e36750100000001c14b8801000000029b55670100000001bce39a0100000001bcf24001000000000000000,0x20000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,127,39],⟨[0,1],[]⟩⟩,[(1527,.height 7),(17576,.height 9),(57831,.vote 4 5),(2372,.vote 8 9),(4643,.nested 4 5),(10346,.nested 8 9),(5703,.slope 7 8)],0x1000000121caa1581000000101b551ec10000000fcdd815810000000dbbe853a10000000fffa876e10000000e0eee4b410000000dcc831ec10000000bcb2e28010000000a178776a1000000081e1e4a81000000103c582db10000000da5dd33010000000daf7d28710000000b30e6c3b100000009bb4be9610000000793fa858100000006195318c1000000054a75554100000005a5f9ad8100000005eab0028100000004700895c1000000047004ec41000000040a428201000000019db43401000000082172a5a10000000630bc238100000004e4a445010000000346f3ba8100000001a9433001000000026c835181000000019dace101000000019db43401000000000000000,0x20000100000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,127,43],⟨[0,1],[]⟩⟩,[(560,.height 7),(17364,.height 9),(60834,.vote 4 5),(40,.vote 6 7),(174,.vote 8 9),(4223,.nested 4 5),(10513,.nested 8 9),(6291,.slope 7 8)],0x100000010a3d98ba10000000ec13ecae10000000e7ac430a10000000c890f2a410000000ea81301810000000cd49286610000000c98296fe10000000ab58eaf210000000890b2a48100000006c76d2a410000000e430652b10000000b86151f210000000c2a550b0100000009881b0da100000007ee55a0010000000638b834c100000004ef89e1a1000000042b90d06100000004ef4ce84100000005249a2bc100000003db6bd8a100000003db75006100000003d40b1d010000000188047201000000077124108100000005521e6481000000029c1200410000000114130c81000000024bf630410000000187f975810000000188047201000000000000000,0x2041000200000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,127,47],⟨[0,1],[]⟩⟩,[(345,.height 7),(16789,.height 9),(61347,.vote 4 5),(1069,.vote 8 9),(4007,.nested 4 5),(10225,.nested 8 9),(6218,.slope 7 8)],0x10000000ff6c5af210000000e29398e610000000de659ce210000000c0a7928c10000000e11575c010000000c521fbfe10000000c18cdad610000000a4b418ca100000008496d19210000000691cca6410000000db5b3b8610000000b1fe1f7410000000b6dbc57a1000000093d5c882100000007af449b01000000060e31f9c100000004c5f42121000000040a29c9e100000004e8e8ad41000000052112d9c100000003d8d5012100000003d8cf82e100000003aaea8c81000000017798580100000004fad433810000000264ae504100000000ed22c981000000023354094100000001778d5b81000000017789b201000000000000000,0x908210040000000000000000000000000000000000000000000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,0,1,1,7,3,31,31,127,55],⟨[0,1],[]⟩⟩,[(1483,.height 7),(13373,.height 9),(62364,.vote 4 5),(1978,.vote 6 7),(5257,.vote 8 9),(3657,.nested 4 5),(7773,.nested 8 9),(4116,.slope 7 8)],0x10000000eb6f56e410000000d281501010000000ceb0c9d410000000b4f181aa10000000d1248dd610000000b907c85810000000b5c2c300100000009cd4bc2c10000000856b1ef0100000006c62d47a10000000d2bafdb010000000af3566b410000000b18ee714100000008ed1d03810000000856bceb8100000006761b89c10000000535a8a04100000004957a280100000004b1a3ef210000000501c27e4100000003c14f94c100000003c1516981000000032103d08100000001406f400100000003f53b350100000002b4d17341000000017467b18100000001e0ac5e41000000014072e9810000000140609a01000000000000000,0x1400400400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,127,63],⟨[0,1],[]⟩⟩,[(1902,.height 7),(12208,.height 9),(64300,.vote 4 5),(2806,.vote 6 7),(4929,.vote 8 9),(3549,.nested 4 5),(6927,.nested 8 9),(3378,.slope 7 8)],0x10000000e180765410000000c9db915010000000c627e1e410000000adb7e99210000000c8891bce10000000b1af4a1810000000ae82fce01000000096de17dc1000000081491d54100000006ab63fae10000000cbac4fec10000000a9300dbe10000000ad276e44100000008bfda198100000007c201f801000000065fdcf5410000000531b238c1000000049aa08401000000046d2b3f6100000004b8b419c1000000038a895d41000000038a87888100000002f361af81000000012e2e660100000002d5556cc100000001a7302e8100000001c5401ac1000000012e2abc81000000012e1fc001000000000000000,0x23104080020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,127,95],⟨[0,1],[2]⟩⟩,[(52195,.vote 4 5),(15777,.vote 8 9),(7117,.nested 8 9),(8897,.late 2 8),(16014,.late 2 10)],0x10000001a265c68a1000000175da6cba1000000159eead7e10000001494f12ea1000000157f01fd510000001494f12ea1000000131606f00100000011cc3b91a10000001176a241610000000e975c8481000000147b82de0100000011b2cd410100000011b2cd41010000000eea17a4010000000eea17a4010000000c216207010000000c982921c100000009f166026100000009721abaa1000000078e7ce1c100000007f44c1d4100000005f73a758100000004f8b9df0100000001fd17260100000006a0e3afc100000004f8ac236100000002fb923e4100000001fd0c298100000001fd172601000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,127,95],⟨[0,1,2],[3]⟩⟩,[(56394,.vote 4 5),(14718,.vote 8 9),(6486,.nested 8 9),(7808,.late 3 8),(14444,.late 3 10),(150,.slope 7 8)],0x100000014dff0b4c10000001350e3f62100000012634e30c10000001334630d2100000012634e30c1000000110d4344410000000fe6abacc10000000f95895b010000000d0550b471000000124666e6010000000fc9c462010000000fc9c462010000000d4d21de010000000d4d21de010000000ad07f5a010000000b3cbe888100000008da0997410000000870c420c100000006c09da281000000071d66138100000005560d7901000000047266aa0100000001c75c440100000005e6a9bc810000000467a2ed4100000002aaff698100000001c754f10100000001c75c4401000000000000000,0x80000000000000000000000000000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,0,1,1,7,3,31,31,127,95],⟨[0,1,2,3],[5]⟩⟩,[(54029,.vote 4 5),(12314,.vote 8 9),(1459,.nested 2 3),(4172,.wait 7 8 7),(9907,.nested 8 9),(16294,.late 5 10),(1824,.slope 7 8)],0x10000000f1b1d62e10000000d5dcf95610000000ee1b60bb10000000d340fea210000000dc62aabe10000000bf3fdd9e10000000b40e6d31100000009d5dde7b10000000c52101d410000000b3f36dc810000000b1577314100000009d56521010000000981e90f01000000080e6a858100000008b3c1cac100000006a0f341610000000672452d610000000528363e4100000005b5eec2c1000000044871b2810000000391b108c1000000016d779201000000046b5b14c1000000030f485461000000022443d5c1000000016d828e81000000016d7c7501000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,127,95],⟨[0,1,2,3,5],[7]⟩⟩,[(54086,.vote 4 5),(11327,.vote 8 9),(6041,.nested 2 3),(2903,.wait 7 8 7),(8783,.nested 8 9),(14409,.late 7 10),(2450,.slope 7 8)],0x10000000a7523d8d10000000e916cb3d10000000cf7e6a9210000000b47d0a5a10000000a890e3d01000000089651b8d1000000088a531e010000000aab7d3791000000086ff5f8c10000000af2a5bd610000000883cd5141000000072a221b4100000006ef590b61000000076ed97371000000058bfe3c1100000005ac87d6e1000000048a06a3410000000507aaf1c100000003c5c0aa810000000324c17b510000000141ec1c0100000003a917ae61000000026732850100000001e2dcabc10000000141e872810000000141e1e041000000000000000,0x0,7⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,127,95],⟨[0,1,2,3,5,7],[9]⟩⟩,[(2145,.vote 2 3),(20885,.vote 3 4),(39619,.vote 4 5),(24261,.vote 5 6),(382,.vote 7 8),(9005,.vote 8 9),(2,.successor 5),(68,.both 7 8),(110,.nested 8 9),(3523,.late 9 10)],0x1000000047940ab0100000004148b6b0100000004146e1f0100000003afb18c0100000002ddfe230100000002e5fdce0100000003a73cb1010000000313eac12100000002e5556441000000028098d141000000024a719b21000000021c00d981000000021dce468100000001b80db10100000002b2685ec100000001ec98b8c100000001ee6625c1000000018abc378100000000cba5bb0100000000c34b1e01000000000e6f0641000000000c79458100000000062a5ac1000000000425fb8100000000042d4e81000000000000000,0x8203018198e170300418301820601831020e00018183040403c01180410180103004181040e0010003008400100140040204080030010c010601040a00800080080020020000000200400000000000000002,44⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,127,95],⟨[0,1,2,3,5,7,9],[23]⟩⟩,[(29876,.vote 2 3),(32245,.vote 4 5),(22767,.vote 5 6),(6169,.vote 8 9),(51,.successor 5),(1395,.both 7 8),(2275,.nested 8 9),(5220,.late 23 10),(1,.slope 7 8)],0x100000004c31515e100000004c02a03e1000000045465a1a1000000044e74f2f100000003b5e08ec10000000482a89cc100000003ab1fd84100000003971097e1000000032b4c35a1000000037b89372100000002ea954c9100000003175c4fd1000000027ba2715100000002dd49cbb100000001ff8f19b10000000225f08a3100000001a6d17161000000013dd3829100000000a883a601000000011dd15dd100000000d65952510000000080a76b310000000055ca25610000000055bf28e1000000000000000,0x80100010208000018000080001000100000040000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,0,1,1,7,3,31,31,127,95],⟨[0,1,2,3,5,7,9,23],[]⟩⟩,[(35,.height 7),(4775,.height 9),(55982,.vote 2 3),(29002,.vote 4 5),(927,.vote 6 7),(4540,.vote 8 9),(2927,.nested 8 9),(1812,.slope 7 8)],0x100000003e7c9bd6100000003e7c9bd61000000035e2c3f61000000024af1436100000003dd51fdc100000002ca1701c100000002ca1701c100000002407983c100000002407983c100000001b6dc05c100000001e0bb044100000001422e070100000001dc3c32e1000000017cfeca4100000001a6ddc8c1000000013d28a08100000001084978810000000069be500100000000a383bdc10000000039d5e881000000009e8200c10000000069ac00810000000069afaa01000000000000000,0x8400000020000000000,5⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,127,127],⟨[0,1],[]⟩⟩,[(89,.height 7),(89,.height 8),(7220,.height 9),(9164,.vote 3 4),(67986,.vote 4 5),(225,.vote 6 7),(15226,.vote 8 9)],0x100000009ebe6d80100000009183e460100000009183e4601000000084495b401000000084495b4010000000770ed22010000000770ed2201000000069d44900100000005c99bfe0100000004f5f36c010000000770ed2201000000069d44900100000005c99bfe0100000004f5f36c0100000004f5f36c0100000004224ada0100000004224ada01000000034ea2480100000004e1949401000000041077dd01000000041077dd01000000033f5b260100000001a7512401000000019d21b801000000000cbb4701000000000517b601000000000517b601000000000000000,0x4000f27ffffffffff67c500069f0400a02020401e001404010200a0081002000c000000000000000000000007f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,57⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,127,159],⟨[0,1],[]⟩⟩,[(2218,.height 8),(3230,.height 9),(49961,.vote 4 5),(20711,.vote 5 6),(23880,.vote 6 7)],0x1000000072beb1e0100000006900cc60100000006900cc60100000005f42e6e0100000006900cc60100000005f42e6e0100000005f42e6e01000000055850160100000004bc71be01000000042093660100000004bc71be01000000042093660100000004209366010000000384b50e010000000384b50e0100000002e8d6b6010000000291fa620100000002113684010000000263c5c50100000001f61c0a0100000001f61c0a010000000185abdc0100000001153bae0100000000b8d27401000000013d49960100000000be5f5a0100000000be5f5a01000000007eea3c01000000000000000,0x6018100380c00000e118000e0001e24860004020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,0,1,1,7,3,31,31,127,191],⟨[0,1],[]⟩⟩,[(4545,.height 8),(4545,.height 9),(69299,.vote 4 5),(6218,.vote 5 6),(13471,.vote 6 7),(1921,.vote 8 9)],0x10000000b5c9a0d010000000a5888e7010000000a5888e701000000095477c1010000000aaab40f0100000009a6a2e90100000009a6a2e90100000008a291c301000000074c557501000000069a6f7701000000079e809d01000000069a6f7701000000069a6f770100000005965e510100000005965e510100000004924d2b0100000004924d2b01000000038e3c050100000005372ea40100000003d0cf7a0100000003e0acc18100000002dc9b9b81000000018619b9010000000104112601000000018619b9010000000104112601000000000000000,0x120741000840a0018000200000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,127,223],⟨[0,1],[]⟩⟩,[(193,.height 8),(2873,.height 9),(8886,.vote 3 4),(43361,.vote 4 5),(24727,.vote 5 6),(19633,.vote 6 7),(327,.slope 8 9)],0x1000000046352cd01000000040b9abf01000000040b9abf0100000003b3e2b10100000003b3e2b101000000035c2aa301000000035c2aa301000000030472950100000002acba87010000000255027901000000030472950100000002acba8701000000025502790100000001fd4a6b0100000001fd4a6b0100000001a5925d01000000010502d90100000000f622410100000001a5925d0100000000f622410100000000ad4acb01000000009e6a330100000000da8662010000000091aeec01000000002ca1c801000000001dc13001000000000000000,0x20220c0e189a0018900400362680006011018a0840004000000c0000000000000000000000000000000001e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,127,255],⟨[0,1],[]⟩⟩,[(218,.height 8),(3009,.height 9),(8836,.vote 3 4),(43822,.vote 4 5),(24037,.vote 5 6),(19998,.vote 6 7),(81,.vote 8 9)],0x100000004c3a7720100000004675431010000000467543101000000040b00f001000000040b00f00100000003aeadaf0100000003aeadaf0100000003525a6e0100000002f6072d010000000299b3ec0100000003525a6e0100000002f6072d010000000299b3ec01000000023d60ab01000000023d60ab0100000001e10d6a010000000184ba2901000000012866e80100000001e10d6a01000000012866e801000000012866e80100000000cc13a701000000010243b90100000000ac2d2601000000000c795c01000000000000000,0x80003844a082080000d89a100400024800000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,0,1,1,7,3,31,31,127,383],⟨[0,1],[]⟩⟩,[(7697,.height 9),(8500,.vote 3 4),(67464,.vote 4 5),(8688,.vote 6 7),(7635,.vote 7 8),(16,.wait 7 8 7)],0x10000000b2d8611010000000a514f8e010000000a514f8e010000000975190b010000000975190b010000000898e288010000000898e2880100000007bcac050100000007ba36270100000006de0e4c0100000009729bd901000000089665560100000007ba2ed30100000006ddf8500100000006ddf850010000000601cccb010000000527fd7e01000000044c3c2b01000000044b3bcf01000000036f7a7c01000000036f7a7c010000000293b9290100000001ba6dbe0100000001b86d06010000000001005c01000000000000000,0x4400002200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,127,511],⟨[0,1],[]⟩⟩,[(10042,.height 9),(74588,.vote 4 5),(15371,.vote 6 7)],0x10000000c5857da010000000b390a0c010000000b390a0c010000000a19bc3e010000000b390a0c010000000a19bc3e010000000a19bc3e0100000008fa6e700100000008fa6e700100000007db20a2010000000a19bc3e0100000008fa6e700100000008fa6e700100000007db20a20100000007db20a20100000006bbd2d401000000059c850601000000047d373801000000059c850601000000047d373801000000047d373801000000035de96a01000000035de96a01000000023e9b9c01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,159],⟨[0,1],[]⟩⟩,[(12602,.height 8),(24939,.vote 4 5),(9395,.vote 5 6),(32901,.vote 6 7),(6019,.wait 5 6 5),(10082,.nested 6 7),(4063,.successor 7)],0x10000000e12407b010000000cb9dbcca10000000c998d8d610000000b4128df010000000f82e691b10000000e329573210000000dbd42af410000000c64de00e1000000084fc303c100000009c87caa4100000006d70bd281000000061ab47d81000000061ab47d81000000055e5d2881000000055e5d2881000000055e60d201000000053245e6e1000000026cfc2b0100000007e76db8910000000439a53ec10000000439a6c01100000001e89b0201000000046a232b410000000178b5fd010000000178b73141000000000000000,0x76800000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,191],⟨[0,1],[]⟩⟩,[(14062,.height 8),(17611,.vote 4 5),(18116,.vote 5 6),(38159,.vote 6 7),(8035,.nested 6 7),(4018,.successor 7)],0x1000000122f6bb841000000109d1a8e41000000109d1a8e410000000f0ac9644100000011ccf88f51000000106d0969110000000ff77a0b010000000e6528e1010000000be62710410000000c591d9b010000000be62710410000000a53d5e6410000000a53d5e64100000008c184bc4100000008c184bc4100000007dba0ce81000000047d841f81000000035e24020100000008fada7841000000059cc9b021000000035e155c01000000023eb8e801000000023eb53e81000000000000000,0x1d98000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,223],⟨[0,1],[]⟩⟩,[(9282,.height 8),(35587,.vote 4 5),(15589,.vote 5 6),(35109,.vote 6 7),(4433,.wait 5 6 5)],0x10000000b25d216810000000a282836610000000a105d2aa10000000912b34a810000000a95243091000000099d6d13610000000985a207a10000000887f8278100000006e7c972c1000000065d0e4fc100000005d255e10100000005479abe0100000005479abe0100000004bcdf9b0100000004bcdf9b010000000432247801000000056de5d0a1000000031cae32010000000449ef83c1000000021f05ac0100000003f2b6f53100000002131ecc0100000001157391c1000000000000000,0x900000000000000000000000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,0,1,1,7,3,31,31,255],⟨[0,1],[]⟩⟩,[(9881,.height 8),(29441,.vote 4 5),(21783,.vote 5 6),(38895,.vote 6 7)],0x10000000d405f44010000000c25aca9010000000c25aca9010000000b0afa0e010000000c25aca9010000000b0afa0e010000000b0afa0e0100000009f047730100000008d594d80100000007bae23d0100000008d594d80100000007bae23d0100000007bae23d0100000006a02fa20100000006a02fa20100000005857d0701000000046aca6c01000000035017d10100000005857d0701000000035017d101000000035017d1010000000235653601000000000000000,0x640000000000000000000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,3,31,35],⟨[0,1],[]⟩⟩,[(20490,.height 7),(69265,.vote 4 5),(10245,.slope 6 7)],0x10000000dbd5774010000000b731e36010000000b731e36010000000928e4f8010000000c983ad5010000000a4e0197010000000a4e0197010000000803c859010000000494727c01000000036f55dd010000000494727c01000000036f55dd01000000036f55dd01000000024a393e01000000024a393e0100000001251c9f01000000036f55dd01000000024a393e0100000005b98f1b010000000494727c010000000494727c01000000036f55dd01000000036f55dd01000000024a393e01000000000000000,0x1e0a10800000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,31,39],⟨[0,1],[]⟩⟩,[(19501,.height 7),(69747,.vote 4 5),(1002,.vote 5 6),(9750,.slope 6 7)],0x10000000d1398dd010000000ae5ab46010000000ae5ab460100000008b7bdaf010000000bfca5bb0100000009ceb8240100000009ceb8240100000007a0ca8d01000000045be281010000000344ef5f010000000572d5a3010000000344e80c01000000045be28101000000022df4ea01000000022df4ea01000000011701c8010000000344ef5f01000000022df4ea01000000045bcc88010000000344d966010000000344d96601000000022de64401000000000000000,0x3c1801800000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,31,43],⟨[0,1],[]⟩⟩,[(19288,.height 7),(68622,.vote 4 5),(2446,.vote 5 6),(9644,.slope 6 7)],0x10000000e02ebf4010000000bdb166c010000000bdb166c0100000009b340e4010000000bdb166c0100000009b340e40100000009b340e401000000078b6b5c01000000056395d401000000033bc04c01000000056395d401000000044fab1001000000033bc04c010000000227d58801000000033bc04c010000000113eac401000000033bc04c010000000227d58801000000044fab1001000000033bc04c010000000227d58801000000000000000,0x78320c00000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,31,47],⟨[0,1],[]⟩⟩,[(18609,.height 7),(69527,.vote 4 5),(2560,.vote 5 6),(9304,.slope 6 7)],0x10000000d84b180010000000b70491d010000000b70491d01000000095be0ba010000000b70491d01000000095be0ba01000000095be0ba01000000074778570100000005330ff401000000031ea79101000000063d407c010000000428d819010000000428d8190100000002146fb601000000031ea79101000000010a3f2e01000000031ea7910100000002146fb601000000031e9198010000000214611001000000000000000,0x3c1883000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,31,55],⟨[0,1],[]⟩⟩,[(16515,.height 7),(904,.vote 3 4),(75804,.vote 4 5),(6778,.slope 6 7)],0x10000000bb53c7b0100000009dcbd020100000009dcbd020100000008043d89010000000aa5b9a50100000008cd3a2c0100000008cd3a2c0100000006f4bab3010000000405a74f010000000343bbc101000000062bbe100100000004533e9701000000051c3b3a010000000343bbc101000000022d27d601000000016b3c48010000000343bbc101000000022d27d6010000000245c2aa010000000183d71c01000000000000000,0x3d070006000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,31,63],⟨[0,1],[]⟩⟩,[(16885,.height 7),(76164,.vote 4 5),(26,.vote 5 6),(6925,.slope 6 7)],0x10000000cc64ad3010000000ae33564010000000ae335640100000009001ff5010000000ae335640100000009001ff50100000009001ff501000000071d0a86010000000539f517010000000356dfa801000000071d0a86010000000539f517010000000539f517010000000356dfa8010000000356dfa8010000000173ca39010000000356dfa8010000000239ea7001000000018c406e01000000000000000,0x1e8620c0000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,31,95,2],⟨[0,1],[]⟩⟩,[(20704,.height 8),(12563,.vote 4 5),(2003,.vote 5 6),(44727,.vote 7 8),(7478,.wait 5 6 5),(12525,.nested 7 8)],0x1000000183dfcce4100000015a81fb1c100000014a82fbe1100000012ce2bf24100000014df4553d1000000133a0031c1000000124225a131000000105f7470310000000f51e1d1710000000d23df8e810000000da1dc8a810000000bcde076c10000000bcde076c100000009f9e4630100000009f9e463010000000825e84f410000000b3ae061010000000727debd8100000004920beaa100000001d40192010000000f19f4f4410000000d6e18a0c10000000b7e25aa410000000be9f9e9c100000009f96ef1310000000825de3901000000073be2ee410000000651d642810000000567daf7c10000000567daf7c1000000047ddfad01000000047ddfad010000000393e4624100000006a8dc7401000000037fdb998100000001d407f681000000000000000,0x1c00000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,0,1,1,7,3,31,95,3],⟨[0,1],[]⟩⟩,[(18659,.height 8),(17039,.vote 4 5),(5430,.vote 5 6),(40846,.vote 7 8),(6739,.wait 5 6 5),(11288,.nested 7 8)],0x1000000167952ee3100000014c64f0cd100000013af630a31000000120250860100000013fd5565f100000012948fbb81000000118ab108510000000fd7ad26f10000000deefcb4410000000c493712410000000c493557010000000aa36fb5010000000aa36fb50100000008fdaa130100000008fdaa13010000000757e471010000000a1ee11a910000000672ecb801000000041e703f1100000001a5c5a2010000000c4939ab210000000aa3732b810000000b7656da2100000009d0905a810000000757e62c410000000685035b4100000005b21ecf0100000004df3bfe0100000004df3bfe01000000040c592d01000000040c592d010000000339765c010000000600730591000000032761740100000001a5c75d41000000000000000,0xe0000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,31,95,5],⟨[0,1],[]⟩⟩,[(14648,.height 8),(16768,.vote 4 5),(26447,.vote 5 6),(27985,.vote 7 8),(5290,.wait 5 6 5),(8862,.nested 7 8)],0x100000011d858e281000000104376054100000010a5d70cc10000000ed191610100000010a5d24be10000000ef8572cc10000000f5ab834410000000d867288810000000af03cde8100000009a51e060100000009113f8081000000085a07348100000007db419781000000070ee85c01000000070ee85c0100000005c3c9838100000007f1e14121000000051003c901000000033bb558e1000000014b13dc010000000988e9d2c1000000085a2e150100000008e354e84100000007b4992a8100000005c3ed6e81000000051e58840100000003d341b281000000032dacc801000000032dacc801000000028817dd8100000004b62f9b210000000279dc1101000000014b16d181000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,3,31,95,7],⟨[0,1],[]⟩⟩,[(13270,.height 8),(34959,.vote 4 5),(17058,.vote 5 6),(21893,.vote 7 8),(4793,.wait 5 6 5),(8028,.nested 7 8)],0x1000000102a8955810000000ebbbdcc610000000ea2041aa10000000d6ca446810000000ef827cd110000000d8fcab0610000000d7610fea10000000c40b12a8100000009e8c266c100000008bccf4ac10000000836cb6e010000000790d3a301000000071dfc39010000000664e087010000000664e087010000000538ed6b0100000007329cae3100000004961b4a0100000002edea74b1000000012bf31c010000000790e4ba8100000006faeb2c810000000538f5f6c100000004a2fc68c1000000037700c10100000002e107330100000002e1073301000000024b0da5010000000444bce831000000023e351201000000012bfba7c1000000000000000,0x180000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,3,31,95,9],⟨[0,1],[]⟩⟩,[(13145,.height 8),(57436,.vote 2 3),(11691,.vote 7 8),(1066,.nested 2 3),(1333,.successor 4),(5133,.wait 5 6 5),(2665,.successor 6),(7531,.nested 7 8)],0x10000000c03e39e410000000aa13519210000000a7d04d79100000009575937f10000000d21fd76410000000b51e95e410000000b34067c2100000009b9fd924100000007a7c1a341000000081dbcb46100000007ebe0f68100000006aec611a100000007a7cb2741000000066697fb01000000052550aa8100000005255628c10000000697603d110000000404a34c8100000003231f867100000001413c540100000006eb9a17e100000005c5eca38100000005fec9b42100000005255ef441000000045a07b861000000034378014100000002a2e2ff0100000002023f56c10000000374496b1100000001822aa4810000000141434ac1000000000000000,0x4000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,31,95,11],⟨[0,1],[]⟩⟩,[(11219,.height 8),(59708,.vote 2 3),(827,.vote 4 5),(10908,.vote 7 8),(1196,.nested 2 3),(859,.successor 3),(1495,.successor 4),(4484,.wait 5 6 5),(2989,.successor 6),(6315,.nested 7 8)],0x10000000a9caf6c810000000988df050100000009475532410000000846cd50c10000000a72e2b1e1000000096cec1b4100000008dbed6eb100000008177fe771000000067b03438100000006b7e8fac100000006ef476f8100000005bb125fa100000006316dc04100000005315fd3010000000449d1428100000004314a92c1000000057b2464610000000349decc8100000002bd90d0c100000001189bf0010000000535e102c100000004976262f100000003a76d57c100000002bd99fc41000000023146860100000001a4ebbcc100000002bd9e8c610000000118a6ec810000000118a4b701000000000000000,0x8000000000002000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,31,95,13],⟨[0,1],[]⟩⟩,[(9527,.height 8),(34066,.vote 4 5),(28846,.vote 5 6),(14584,.vote 7 8),(1269,.successor 4),(3807,.wait 5 6 5),(2538,.successor 6),(5362,.nested 7 8)],0x10000000a319b7881000000092b4117a10000000916d22f610000000834c63d810000000b3393c4310000000a1f280ea10000000a576d6161000000094f07520100000005b696cd41000000068423a6c100000005976adf010000000511ae6bc100000005008d0b8100000004a78f100100000003c9a1190100000003b93ffb8100000004a784039100000002caf0e7010000000253be505100000000ee52be0100000005afcfab61000000051e92fb010000000342020dc100000001dc96d60100000001657120810000000253b5289100000000ee4b6b0100000000ee458241000000000000000,0x0,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,0,1,1,7,3,31,95,15],⟨[0,1],[]⟩⟩,[(9298,.height 8),(34476,.vote 4 5),(29175,.vote 5 6),(14386,.vote 7 8),(1239,.successor 4),(3716,.wait 5 6 5),(2477,.successor 6),(5234,.nested 7 8)],0x100000009f2bf1d0100000008f2b3768100000008dec19781000000080228a6010000000adbdacb4100000009e0cb9c8100000009ccd9bd810000000915b089810000000593483101000000065bf099810000000574e76c0100000004f2690cc100000004e1ae3681000000048adcdf0100000003b232900100000003a23f4f81000000048addfc0100000002b9b7b90100000002456664c100000000e88b400100000004ff3de981000000032e09398100000001d13b1f01000000015ce32f81000000024581dc0100000000e8a1390100000000e8937701000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,3,31,95,23],⟨[0,1],[]⟩⟩,[(7043,.height 8),(40647,.vote 4 5),(31768,.vote 5 6),(10943,.vote 7 8),(675,.successor 3),(381,.wait 3 4 3),(2859,.wait 5 6 5),(1767,.successor 6),(3916,.nested 7 8)],0x100000008f5998cc100000008481ad7c10000000838c282810000000762989ac1000000079d51763100000006fd899d2100000006ee3147e1000000064a93598100000005979420c100000004e4a6d24100000004236c802100000003b72483710000000325521c0100000002cbd3f401000000037ebdc6c100000002cbcca101000000037eb9d2110000000218d7a40100000001bf55599100000000b2edaa0100000002cbdd78c1000000027266ff410000000165f4c8c1000000010c7a780100000001bf67a91100000000b2fc500100000000b2f03741000000000000000,0xa9c5b53e20000002080000100000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨⟨[0,0,1,1,7,3,31,95,31],⟨[0,1],[]⟩⟩,[(7342,.height 8),(42396,.vote 4 5),(32526,.vote 5 6),(9135,.vote 7 8),(3099,.wait 5 6 5),(1550,.successor 6),(3952,.nested 7 8)],0x1000000084659ef81000000077c9c9221000000076bfa78e100000006a23d1b8100000008a2a35a3100000007dd0e832100000007cc6c69e10000000702af0c8100000004ed7e2e41000000054df01f41000000042b88930100000003b223ea0100000003b223ea010000000338bf41010000000338bf41010000000307f7760100000003c9dd45110000000245ee9c0100000001e4ebc31100000000c1fa340100000002a7046941000000012305f40100000001e4ebc31100000000c1fa340100000000c1f59b41000000000000000,0x8000010800002000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,31,95,35],⟨[0,1],[]⟩⟩,[(6833,.height 7),(6833,.height 8),(63798,.vote 4 5),(22536,.vote 5 6)],0x10000000dbee2f6010000000c37e630010000000c37e630010000000ab0e96a010000000cfb6493010000000b7467cd010000000b7467cd0100000009ed6b070100000007a2efde0100000006df717b0100000007a2efde0100000006df717b0100000006df717b01000000061bf31801000000061bf3180100000005174a940100000005174a940100000003d177ef01000000024a7b29010000000186fcc6010000000494f6520100000003d177ef0100000003d177ef01000000030df98c01000000030df98c01000000024a7b29010000000186fcc601000000000000000,0x3880c0000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,31,95,39],⟨[0,1],[]⟩⟩,[(6362,.height 7),(6362,.height 8),(64477,.vote 4 5),(22800,.vote 5 6)],0x10000000ccc543c010000000b604ae0010000000b604ae00100000009f44184010000000c164f8e010000000aaa4632010000000aaa463201000000093e3cd601000000071c2ecc0100000006662a1e0100000007d2337a0100000006662a1e01000000071c2ecc0100000005b025700100000005b025700100000004bd74880100000004bd748801000000038e17660100000002220e0a01000000016c095c01000000038e17660100000002d812b80100000002d812b80100000002220e0a01000000016c095c01000000000000000,0xe201800000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,31,95,43],⟨[0,1],[]⟩⟩,[(6107,.height 7),(6107,.height 8),(64698,.vote 4 5),(23088,.vote 5 6)],0x10000000cf7bb13010000000b9a4911010000000b9a4911010000000a3cd70f010000000b9a4911010000000a3cd70f010000000a3cd70f0100000008df650d010000000781f30b0100000006248109010000000781f30b0100000006d33a0a0100000006248109010000000575c8080100000005ea435e01000000048cd15c01000000048cd15c0100000003699d0501000000020c2b0301000000015d72020100000003699d050100000002bae40401000000020c2b0301000000015d720201000000000000000,0xe20300010000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,31,95,47],⟨[0,1],[]⟩⟩,[(5707,.height 7),(5707,.height 8),(65898,.vote 4 5),(22687,.vote 5 6)],0x10000000c1e4b03010000000ad7bc61010000000ad7bc610100000009912dbf010000000ad7bc610100000009912dbf0100000009912dbf01000000084a9f1d010000000704107b0100000005bd81d90100000007a757cc010000000660c92a010000000660c92a01000000051a3a8801000000058714be010000000440861c010000000440861c01000000033064950100000001e9d5f30100000001468ea201000000028d1d440100000001e9d5f30100000001468ea201000000000000000,0x3c60300401000000000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,0,1,1,7,3,31,95,55],⟨[0,1],[]⟩⟩,[(4024,.height 7),(4024,.height 8),(9238,.vote 3 4),(58524,.vote 4 5),(24189,.vote 5 6)],0x10000000971adc801000000088b6c7801000000088b6c780100000007a52b280100000007a52b280100000006bee9d80100000006bee9d80100000005d8a88801000000047f469001000000040c25e801000000069889a00100000005b248500100000004cc07000100000003e5c5b001000000039905400100000002ff84600100000002ff846001000000023fa34801000000015961f80100000000e641500100000001cc82a001000000015961f80100000000e6415001000000000000000,0x7090400000800000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,31,95,63],⟨[0,1],[]⟩⟩,[(3681,.height 7),(3681,.height 8),(3692,.vote 3 4),(52414,.vote 4 5),(30955,.vote 5 6),(5576,.vote 7 8)],0x100000009768ae60100000008a3ea000100000008a3ea00010000000806199c01000000083a48fc010000000767a816010000000767a81601000000069507300100000005c2664a0100000004efc56401000000062c074e01000000058e36ea0100000004efc56401000000041d247e01000000041d247e01000000034a83980100000002e13325010000000277e2b201000000013bf1590100000000d2a0e601000000013bf1590100000000d2a0e601000000000000000,0x30200010000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,31,95,95],⟨[0,1],[]⟩⟩,[(4176,.height 7),(4176,.height 8),(48094,.vote 4 5),(33949,.vote 5 6),(5786,.vote 7 8),(3818,.wait 5 6 5)],0x10000000925c3110100000008410e33c1000000082c902e410000000747db5101000000089eeb8da100000007bf5631c100000007aad82c4100000006c6234f010000000555758b8100000004d3bd898100000004667fca0100000003e4c7c80100000003e4c7c80100000003630fc60100000003630fc60100000002e157c40100000004aac5b9e100000002ccdba00100000002556409e100000000eef3e00100000002556409e100000000eef3e00100000000eef5c181000000000000000,0x110008000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,31,95,127],⟨[0,1],[]⟩⟩,[(3440,.height 7),(3440,.height 8),(748,.vote 3 4),(52202,.vote 4 5),(36840,.vote 5 6),(3330,.vote 7 8)],0x1000000088a9f640100000007c5c8c40100000007c5c8c401000000070ba5660100000007b062400100000006eb8ba00100000006eb8ba0010000000626b500010000000561de6001000000049d07c001000000057744e40100000004bd218601000000049d07c00100000003d831200100000003d831200100000003135a800100000002b0ef3001000000024e83e001000000012741f00100000000c4d6a00100000000c4d6a001000000000000000,0x84000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,31,95,223],⟨[0,1],[]⟩⟩,[(8808,.height 8),(50985,.vote 4 5),(36001,.vote 5 6),(4207,.wait 5 6 5)],0x100000009980ef98100000008a75983a10000000890c4ff6100000007a00f8981000000090ec71d710000000823b6c8a1000000080d224461000000071c6cce8100000005917b9541000000050dd8da41000000048a2d170100000004068a5c0100000004068a5c010000000382e7a1010000000382e7a10100000002ff44e6010000000526f4b56100000002f3ff280100000003bf2169d100000001f7ff700100000001074e7e41000000000000000,0x600000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,3,31,95,255],⟨[0,1],[]⟩⟩,[(7958,.height 8),(57255,.vote 4 5),(34786,.vote 5 6)],0x100000009c87b760100000008e4cd540100000008e4cd540100000008011f320100000008e4cd540100000008011f320100000008011f3201000000071d7110010000000639c2ee01000000055614cc010000000639c2ee01000000055614cc01000000055614cc01000000047266aa01000000047266aa01000000038eb88801000000038eb8880100000002ab0a660100000002ab0a660100000001c75c4401000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,3,31,127],⟨[0,1],[]⟩⟩,[(17563,.height 7),(82437,.vote 4 5)],0x100000011aa5549010000000fb3da08010000000fb3da08010000000dbd5ec7010000000fb3da08010000000dbd5ec7010000000dbd5ec7010000000bc6e3860100000009d068450100000007d9ed04010000000bc6e3860100000009d068450100000009d068450100000007d9ed040100000007d9ed040100000005e371c30100000005e371c30100000003ecf68201000000000000000,0x600000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,3,35],⟨[0,1],[]⟩⟩,[(3749,.height 3),(33739,.height 6),(17526,.vote 4 5),(14995,.gap 3 5),(14995,.nested 4 5),(14995,.successor 5)],0x10000001eb946be010000001ca0ffc141000000170af6e341000000170af4242100000011ce4914e100000012da68e9c10000000ea9e243410000000ea9e06e810000000df72260010000000648cf7801000000170aedbb8100000012da68e9c10000000df71ba9410000000a795534210000000a7959c80100000004308a50010000000df71ba9410000000a795534210000000648c9f9c1000000043086a68100000004308a5001000000000000000,0x2000,4⟩,
  ⟨⟨[0,0,1,1,7,3,39],⟨[0,1],[]⟩⟩,[(35461,.height 6),(12280,.vote 4 5),(1866,.successor 1),(18664,.gap 3 5),(14931,.nested 4 5),(16797,.successor 5)],0x10000001d339871010000001bbdcbb14100000016bc335041000000166c2aba21000000116a942de1000000122581e0c10000000e645516410000000e2ef796810000000de7cf09010000000641e30201000000188240446100000012c5cf79c10000000e99d81f610000000a6de384210000000a6de81801000000042bf670010000000a6de38421000000042bf2c681000000042bf67001000000000000000,0x100,4⟩,
  ⟨⟨[0,0,1,1,7,3,43],⟨[0,1],[]⟩⟩,[(41143,.height 6),(23592,.vote 4 5),(23510,.nested 4 5),(11755,.successor 5)],0x1000000237892770100000020d7ee6b810000001ce6fdd8810000001a4659cd010000001f338a2e410000001d8f224781000000199e31b48100000016fd8da9010000000d2330900100000009da646c010000001c76d9598100000015e545f38100000015e5438281000000106bf38c4100000009da646c01000000069198480100000009da596f81000000069190f501000000000000000,0x40,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,0,1,1,7,3,47],⟨[0,1],[]⟩⟩,[(40916,.height 6),(24012,.vote 4 5),(23381,.nested 4 5),(11690,.successor 5)],0x100000023466b1c0100000020a97d61c10000001cbe1d5e410000001a212fa4010000001f076d26a10000001d65576d410000001979f769c100000016dd09af810000000d1094288100000009cc6e34010000001cbe42b8c100000015c670464100000016dd29baa10000001054d4a9e100000009cc7cda010000000688533c01000000068856e581000000000000000,0x40,4⟩,
  ⟨⟨[0,0,1,1,7,3,55],⟨[0,1],[]⟩⟩,[(29782,.height 6),(28783,.vote 4 5),(6474,.successor 1),(18128,.gap 3 5),(5179,.nested 4 5),(11654,.successor 5)],0x1000000156afd050100000014429b9b4100000014428a844100000011389e43210000000e2e9cf3610000000c27ffc0c10000000c27f4c4410000000a2154d2810000000d81b557010000000613fef601000000133f15ec610000000f31cfa0410000000a463b3bc100000007865ea2810000000a213b3001000000040d4ae001000000040d4ae001000000000000000,0x400000,4⟩,
  ⟨⟨[0,0,1,1,7,3,63],⟨[0,1],[]⟩⟩,[(32914,.height 6),(67086,.vote 4 5)],0x10000001d6d6ab00100000019bfbd5a0100000019bfbd5a01000000161210040100000019bfbd5a0100000016121004010000001612100401000000126462ae010000000eb6b558010000000b09080201000000126462ae010000000eb6b558010000000eb6b558010000000b090802010000000b09080201000000075b5aac01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,5,2,2],⟨[0,1],[]⟩⟩,[(12987,.height 7),(22850,.vote 4 5),(23609,.vote 5 6),(13760,.vote 6 7),(3437,.both 3 4),(5500,.nested 4 5),(8561,.both 5 6),(9297,.nested 6 7)],0x10000000dcfa8f3410000000c0ed39a410000000bcf7511810000000ab8cffe510000000a13b732810000000964911ff1000000092e401871000000083f688fc10000000702a2a2c100000004f2d0b1e100000006ed0ecb11000000062f8d691100000004a4fd03b1000000041fb98ed1000000041fa73f51000000027966a32100000007c4d340c10000000693267d61000000062fa3054100000004a2af9e11000000041fcb90f100000003b6221321000000020fe01c8100000003b62a8e61000000020fe72de1000000020fd4de6100000000d324bc0100000009465ee94100000007ef1bee410000000702aab05100000005ae6bd1f100000004f2d59fc1000000041fa210c10000000279627de100000003b61f3511000000020fddb8d1000000020fcb695100000000d31d2b2100000005905ba73100000004a2a741c1000000041fc4996100000002cb85bb0100000002797e1e61000000020fd924f100000000d32827a1000000020fe0365100000000d32dcf2100000000d31f2921000000000000000,0x200000603a8ea940000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,5,2,3],⟨[0,1],[]⟩⟩,[(10206,.height 7),(921,.vote 3 4),(22449,.vote 4 5),(28816,.vote 5 6),(18503,.vote 6 7),(2319,.both 3 4),(3710,.nested 4 5),(5774,.both 5 6),(7302,.both 6 7)],0x10000000a7803b421000000094cc0cbf10000000943037db1000000085805103100000007ffa43ab1000000074aee7c710000000742955df10000000669fc336100000005792edd4100000003f9dff50100000005a81ada1100000004f719432100000003e1a83ee100000003504095b1000000035049bd7100000002182ee40100000005973c736100000004b330277100000004a54d3601000000036d0fa491000000030c168ac100000002d291855100000001a814cea100000002fa242dc100000001a81f03e100000001a8282ba100000000c4e0d5c100000005745c9f3100000004e2114e5100000003d4faba91000000035678dc6100000002c81bf12100000001ab3d73c100000002a876c1e100000001640e7f51000000016417a711000000008e6d38810000000336a14f3100000002ef93089100000001e27c74d100000001ab3132e100000001640ae3e1000000008e6302c1000000018b9b81b1000000008e6b2d61000000008e728061000000000000000,0x7500f7479adcc20000000080000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,0,1,1,7,5,2,5],⟨[0,1],[]⟩⟩,[(10222,.height 7),(22742,.vote 1 2),(769,.vote 3 4),(16514,.vote 4 5),(20813,.vote 5 6),(7837,.vote 6 7),(2561,.both 3 4),(4098,.nested 4 5),(6378,.both 5 6),(8066,.both 6 7)],0x10000000a27b1946100000008ea407071000000092ea4fbf1000000081e0423d10000000893ef425100000006dd919451000000071830e75100000006251510a100000005391a987100000003afd42d01000000058b208b9100000004bcdb46e100000003b70981d10000000312925b41000000031289338100000001d7ea96010000000637d861e100000005491229b100000004bcc71581000000037c531f61000000031281877100000002c3d595b1000000018938af6100000002e4eaf4c100000001894a16d1000000018940ef11000000009d4a5f41000000061c311fb1000000055a3577310000000454623ab100000003afeb93a10000000312964b1100000001d7f50f4100000003649c3e3100000002e4fc292100000001df2a64110000000189586d2100000001894f4561000000009d55d78100000003338904f100000001d7ea0d2100000001893fb051000000009d49604100000001aa519451000000009d574ca1000000009d4ff9a1000000000000000,0x18e731dacc8020000000003100000000c6000000000,8⟩,
  ⟨⟨[0,0,1,1,7,5,2,7],⟨[0,1],[]⟩⟩,[(8187,.height 7),(26895,.vote 1 2),(1159,.vote 3 4),(15565,.vote 4 5),(21178,.vote 5 6),(10115,.vote 6 7),(2051,.both 3 4),(3282,.nested 4 5),(5108,.both 5 6),(6460,.both 6 7)],0x10000000831b541210000000733769691000000074a8a60510000000697a6e17100000006ded01df1000000057fb54df100000005937d1f7100000004ebf188e1000000042eef3ff100000002f3f5d70100000004638ad15100000003e2b9222100000002de9134610000000276016e110000000275f846510000000179fda501000000050c66a311000000044d29b78100000003e29f296100000002caadcf810000000275ebc9710000000236e95151000000013af1e1010000000268b847e1000000013b00b831000000013af79071000000007dfd13810000000460b409b100000002f3fd3ae10000000275f97bb10000000179fe9c810000000268c1e7a1000000013b08bd51000000013aff9591000000007e037e0100000002a7a7d0b10000000179f2c0e1000000013af0c0b1000000007df7a081000000016cbcbf71000000007e037fe1000000007dfc2ce1000000000000000,0x23ba3ab18400300000000000871800000000000106d38000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,5,2,9],⟨[0,1],[]⟩⟩,[(8099,.height 7),(22597,.vote 1 2),(6386,.vote 3 4),(18464,.vote 4 5),(24246,.vote 5 6),(8568,.vote 6 7),(1918,.nested 4 5),(4019,.both 5 6),(5702,.both 6 7)],0x1000000093c787fe10000000840508b91000000084458d2b100000007aba4c1510000000894eda7a100000006ad84d7e100000006b0f9a72100000005bb8ad7a10000000387892801000000037ee8cb6100000004711a133100000003c1e5e8a1000000039aae957100000002e9cf816100000001ec11da8100000001cb76602100000004e27d63b1000000042aed33b100000004109f36710000000354daa69100000002cbb6792100000001d9207fd10000000174d39b410000000230b116610000000174e7cff100000000d9ba03e100000000a1236bc1000000051eaad70100000003d865730100000003dbda42410000000336fd28a1000000019b7e882100000001b74452310000000156f6f40100000000892f88a100000001f83f14d1000000019b6e8ec100000000891f76e100000000892fa101000000000000000,0x300000095ce6bb330d3100040c00000000000001000e12000000000080081a9208000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,0,1,1,7,5,2,11],⟨[0,1],[]⟩⟩,[(7182,.height 7),(23714,.vote 1 2),(6075,.vote 3 4),(17995,.vote 4 5),(25004,.vote 5 6),(9710,.vote 6 7),(1700,.nested 4 5),(3564,.both 5 6),(5056,.both 6 7)],0x1000000083c99ce81000000075cfedcc1000000075d03ebc100000006df0ce0010000000786f7ae8100000005ec029a8100000005d9cd008100000005156d438100000003214f48810000000319a4fa8100000003ece5bd810000000354d9a2e1000000031cdc7a2100000002954fb0e100000001b46285810000000197749f81000000045500de4100000003b2361041000000039adc274100000002f460e7c1000000027ac1634100000001a3aca541000000014ab4186100000001f1177d01000000014aa2a08100000000c11baa01000000008eea2c010000000368e4d48100000002d9c49381000000016ce6768100000001300642e10000000079a0478100000001bf33da41000000016ce3bd010000000079a5e781000000007997ee01000000000000000,0xc4000457395da730d31000080e000000000000010081e1a60000000000003001419934c84200000000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,7,5,2,13],⟨[0,1],[]⟩⟩,[(8191,.height 7),(28933,.vote 1 2),(5947,.vote 3 4),(16763,.vote 4 5),(21879,.vote 5 6),(5986,.vote 6 7),(218,.successor 3),(1991,.nested 4 5),(4173,.both 5 6),(5920,.both 6 7)],0x1000000091b80d12100000008222b7491000000082a8018d100000007886ae8e1000000082e072de10000000665cf2fe100000006824a7261000000058ff0d221000000039dae50610000000356581b6100000004712c46e100000003c1385141000000037319b7b100000002c7f3fd0100000001f271022100000001ab27b1210000000540feea71000000048ede5471000000042c0b85310000000356a6492100000002c7fcb1f100000001daae5bb10000000163f894610000000239a03e410000000163f9362100000000d59b7f01000000008e5f120100000004019ea1610000000356748a2100000001ab3ae56100000001c7fc81b10000000164065001000000008e698d2100000001ab37e2c1000000008e67cb21000000008e684c81000000000000000,0x20000873334cc244000c000000002086a4804000000020321cccd3212200000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,5,2,15],⟨[0,1],[]⟩⟩,[(7584,.height 7),(24014,.vote 1 2),(6074,.vote 3 4),(18407,.vote 4 5),(24408,.vote 5 6),(8614,.vote 6 7),(1796,.nested 4 5),(3764,.both 5 6),(5339,.both 6 7)],0x100000008a510033100000007b8f0b80100000007bcb7b8d10000000732d00a2100000007dc4fa4a1000000062a59e4a1000000062d96c0c1000000055e3797a1000000034e172b310000000345ff04e100000004254a09310000000384b82c410000000349853c8100000002ba5e69a100000001ccc8a05100000001ae3c302100000004e8d76711000000043cec2c1100000003ce9b78b1000000032a3fa361000000029e51669100000001bb23bb01000000015d316171000000020d111cf1000000015d37b75100000000cbeac1f10000000096ea07e100000003028f7821000000018140ed4100000001411555f100000000806820610000000181571701000000008070ac81000000008075be01000000000000000,0x30008ae733a661a620000180000000000080386980000000004081926240200000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,0,1,1,7,5,2,23],⟨[0,1],[]⟩⟩,[(7263,.height 7),(19468,.vote 1 2),(19013,.vote 4 5),(31883,.vote 5 6),(15110,.vote 6 7),(1880,.both 3 4),(1880,.both 5 6),(3503,.both 6 7)],0x1000000084615b1e1000000076eec1fb1000000075dbbfe4100000006c0cc988100000007380d4af1000000060408c0f100000005f54d369100000005669cc64100000005660efa41000000040c2454e1000000032abbe27100000002b4615da100000002225c1f6100000001cd694691000000035f70bce1000000023f4568210000000443a9963100000003a6410db10000000327a5d141000000026acaeab100000002071ff9b100000002b3440c9100000001afb40fb100000001cd34444100000000e66c043100000001afb40fb100000000e5e1aa6100000002417925f1000000015a7f55c10000000120bc92f100000000738213610000000120b3f58100000000737b2f0100000000737b2f01000000000000000,0xd406a0c31dac000000000000000000000000800000000000000040410000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,5,2,31],⟨[0,1],[]⟩⟩,[(4520,.height 6),(2426,.height 7),(24808,.vote 1 2),(5082,.vote 3 4),(23028,.vote 4 5),(28095,.vote 5 6),(9782,.vote 6 7),(2260,.both 5 6)],0x100000007d3a220810000000708277a410000000708277a410000000681d897810000000735901c8100000005a81c108100000005a81c108100000004e1620a810000000386540b810000000340eb7d8100000002d9476901000000024dfabaa100000002672e284100000001e5dd7e8100000001e5dd7e8100000001a074f081000000043eccff0100000003b8bbb5010000000340ec4bc100000002ac992101000000022b48774100000001cebb72c1000000015b0cc9a1000000015b0ac60100000000d039aa0100000000d039aa01000000008ad11c0100000001a0782981000000008ad2b881000000008ad2b881000000000000000,0x1000a33934ce1a620001c000000000000080493b4e0000000000000041419934cc24400000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,5,2,37],⟨[0,1],[]⟩⟩,[(6781,.height 6),(13097,.height 7),(42990,.vote 4 5),(16920,.vote 5 6),(6316,.both 3 4),(10106,.nested 4 5),(3790,.successor 5)],0x100000011dc69be810000000fb0fb04410000001156a703c10000000eae4ece810000000d84b8a6010000000ba659e1410000000d0fc8bc410000000ae456588100000009f9b3a44100000006585132010000000e164440c10000000b98ebef8100000009c698e09100000007aad6a7c100000007aacbab41000000047eb414010000000a07b5a201000000089e486ec1000000089e42968100000005964da94100000005964ba781000000056daa7a41000000028e498f0100000007aac5a601000000047eaf0fa1000000047ea5e7e100000002148d020100000008c9939e3100000006d1f6b8010000000533737b6100000003ca029ea100000003c9f976e10000000184030e0100000003c9f472810000000183ff0a810000000183f7b781000000000000000,0xe0000000191d88c80000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,2,39],⟨[0,1],[]⟩⟩,[(6593,.height 6),(12735,.height 7),(43834,.vote 4 5),(17185,.vote 5 6),(6142,.both 3 4),(9827,.nested 4 5),(3685,.successor 5)],0x1000000115dd2c9410000000f41c2b5a100000010dbc441e10000000e4641f1010000000d24d27f410000000b53b596a10000000cb324a1210000000a9716624100000009b30b0421000000062b5033010000000e449560c10000000b46e0a78100000009d6e5f1c100000007748c17e10000000774919621000000045edfe28100000009c0a93201000000086139b16100000008613d5901000000056eb0fea1000000056eb25d410000000547479221000000027c2d5401000000077495b201000000045ee34f11000000045ee7e2f10000000205d85c0100000006a1b2e10100000003af264b9100000003af2adf71000000017941260100000003af2e4c01000000017943e3410000000179478cc1000000000000000,0xc0000000323b119000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,0,1,1,7,5,2,45],⟨[0,1],[]⟩⟩,[(6859,.height 6),(9603,.height 7),(9930,.vote 3 4),(43037,.vote 4 5),(22339,.vote 5 6),(5488,.nested 4 5),(2744,.successor 5)],0x100000010f3c090010000000f1cc54601000000102f8b12010000000e502405010000000e2e776a010000000c1c9ae2010000000d081fda010000000abb62140100000007aa602a010000000621e688010000000bc80a52c100000009b5d8f4010000000901e8ce2100000006e6395201000000051c401c0100000003d53015010000000932efc5010000000820314c01000000082e3d7d0100000005fab45a01000000055db85d010000000310f34401000000024cb6730100000006220b270100000003d5426481000000024cb67301000000018879a201000000055dc3598100000003d5426481000000018879a2010000000188884801000000000000000,0x7018580000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,2,47],⟨[0,1],[]⟩⟩,[(6747,.height 6),(9446,.height 7),(9851,.vote 3 4),(43380,.vote 4 5),(22479,.vote 5 6),(5398,.nested 4 5),(2699,.successor 5)],0x100000010af3b0f010000000edff1fc010000000fee3637810000000e17d7c9c10000000df3267a410000000be9f35a810000000cd19b8d810000000a8e7e6101000000078a550a0100000006084408010000000bb5aa5801000000098d2c5b01000000090c74b20100000006c95785810000000506e35c0100000003c52a8501000000090c71088100000007fe307681000000080f93c1c100000005e1af5281000000054742da0100000003042204010000000243198301000000060856578100000003c533acc10000000243198301000000018211020100000003c533acc100000001821102010000000182185501000000000000000,0x1c061380000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,2,55],⟨[0,1],[]⟩⟩,[(4836,.height 6),(9257,.height 7),(65182,.vote 4 5),(16303,.vote 5 6),(4421,.wait 3 4 3)],0x10000000d71c134c10000000bea6a45210000000bea6a45210000000aa59a54710000000a2133dd01000000090c7c0501000000090c7c050100000007f7c42d0100000008a84d8e2100000005ce547d0100000007e15dd221000000067069d4f10000000557c27c0100000004430aa4010000000658a9982100000003f002898100000007e002cd6100000006e307c9c10000000652baf47100000004b99ca501000000042f40b901000000056a260621000000031a88e101000000044303d321000000021d90230100000003effcdb710000000211b0960100000002b3c5edf10000000114b7d8010000000114b34cc1000000000000000,0xe0c8000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,2,63],⟨[0,1],[]⟩⟩,[(5831,.height 6),(5831,.height 7),(7242,.vote 1 2),(7845,.vote 3 4),(50816,.vote 4 5),(22436,.vote 5 6)],0x10000000c9b51d9010000000b4daacf010000000b4daacf010000000a6d3850010000000ba4034d01000000091f914601000000091f91460100000007d1ea3c01000000068443320100000005369c280100000006f37ae001000000058a05ea8100000005a5d3d60100000004582ccc0100000004582ccc01000000034221990100000005dd6fad0100000005369c2801000000048fc8a30100000003e8f51e010000000342219901000000029b4e140100000001f47a8f01000000034221990100000001f47a8f0100000001f47a8f01000000014da70a01000000014da70a01000000000000000,0x700c08e000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,2,66],⟨[0,1],[]⟩⟩,[(9604,.height 3),(33333,.height 7),(5012,.successor 1),(6752,.gap 3 6),(13085,.nested 4 6),(15236,.both 5 6),(16977,.successor 6)],0x10000002822f88871000000218294ed710000001a4008eda10000001b9127158100000016580e86c100000017617b1b0100000012f0367b0100000012b5146b41000000141b8c4d610000000c2fb3e30100000012f038bc8100000012b5173d210000000ba05e66810000000b10f2cb810000000c2fb74541000000057be5288100000026504a7b710000001fad057ae100000019974b5e01000000153252bd3100000010738c6801000000107386e9c10000000923bbca2100000010738fca410000000923c32fe10000000923be9c0100000003a7e5d8010000001a8e2235f1000000153252bd3100000010738c68010000000c8b92eb810000000923c05e010000000923bbca2100000003a7e396810000000923c32fe100000003a7e9818100000003a7e5d801000000000000000,0x800,4⟩,
  ⟨⟨[0,0,1,1,7,5,2,67],⟨[0,1],[]⟩⟩,[(9544,.height 3),(33333,.height 7),(5034,.successor 1),(6800,.gap 3 6),(13075,.nested 4 6),(15224,.both 5 6),(16990,.successor 6)],0x1000000281702d8b10000002178b161f10000001a39e1df410000001b894d0a410000001652a0f101000000175a0822a100000012eb80dd8100000012af553d610000001417691c410000000c2d2ca40100000012eb900a8100000012af6835a10000000b9d3290810000000b0d31ad410000000c2d436781000000057aba980100000026d51e03110000001fa6c62ad100000019923fd621000000152e152bb10000001070410d410000001070468b810000000921e1e041000000107057d0c10000000921f044a10000000921f4d88100000003a7276a01000000152e2ece3100000010705706410000000c89152da10000000921ef9be10000000921f42fc100000003a726e301000000092202942100000003a732668100000003a7361001000000000000000,0x800,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,0,1,1,7,5,2,71],⟨[0,1],[]⟩⟩,[(9293,.height 3),(33333,.height 7),(5127,.successor 1),(6997,.gap 3 6),(13032,.nested 4 6),(15174,.both 5 6),(17044,.successor 6)],0x100000027e52ebc41000000214f92f2610000001a209cb9b10000001b68b45fe1000000163ca9d561000000173b69d91100000012d8688f410000001297c6341100000014067c60910000000c22ec9e0100000012d872f9810000001297d338e10000000b904387810000000afd9db3610000000c22fc3d6100000005761cd4c10000002749bd72810000002021748181000000197cad77910000001598b6e9c10000001062661da10000001062661da1000000091a2e49b1000000106275bd01000000091a3b4e81000000091a3b4e8100000003a410660100000010627c16a1000000091a409931000000091a40993100000003a414a1c1000000091a4d9e0100000003a41f0c0100000003a41f0c01000000000000000,0x800,4⟩,
  ⟨⟨[0,0,1,1,7,5,2,75],⟨[0,1],[]⟩⟩,[(658,.height 4),(40808,.height 7),(1847,.successor 1),(17413,.nested 4 6),(20889,.both 5 6),(18384,.successor 6)],0x10000002baacb79210000002486d77b110000001dddfcc3f10000001d8ed0aa510000001f31c5a49100000022054449710000001a8680eee10000001b0d3d78b1000000140ca3778100000010b5284e0100000013d7bea35100000013a2f27661000000108042ce41000000104b76a1510000000a0651b0410000000784be7ea10000002a16bebed100000022bdfcbf110000001b9127eca10000001d0f8406e1000000168e0d873100000010b51160f10000000c87cda8c100000010b50f5e410000000c87cbfbe10000000784aad80100000005031c9001000000113318c7110000000c87d23ca100000005032190a10000000503203981000000000000000,0x200,4⟩,
  ⟨⟨[0,0,1,1,7,5,2,79],⟨[0,1],[]⟩⟩,[(489,.height 4),(40793,.height 7),(1945,.successor 1),(17513,.nested 4 6),(20847,.both 5 6),(18414,.successor 6)],0x10000002b872716010000002469c84d110000001dcbc365410000001d784015510000001f1efd06f100000021e982ad810000001a761797210000001af7fa75c1000000140231a5b100000010ac7e8d0100000013ca9e40e10000001392f504d10000001074f272c1000000103d4936b10000000a01176cf10000000780d1cd610000002a013da3a100000022ac3b1ce10000001b830f27510000001dabb73d6100000016828b47d100000010ac7a33910000000c815c1df100000010ac9013410000000c816e58610000000780ce130100000005008962010000000c8173015100000005008d1c6100000005009bb181000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,5,2,87],⟨[0,1],[]⟩⟩,[(33185,.height 7),(2550,.successor 1),(11561,.wait 1 2 1),(16725,.gap 3 6),(2040,.nested 4 5),(17480,.both 5 6),(16460,.successor 6)],0x10000001c304d76410000001812e8a9c1000000187117a461000000169280310100000011b7da69210000000fd942f5c100000010f70f1fc10000000f187c5fc1000000148f850f410000000c7601cc0100000010f71258c10000000f187f98c1000000097d05ef01000000079e7c95c10000000c7606a181000000059b8174010000001b5d0f1e0100000016f6b3f30100000015f198b6410000000e29fd9d010000000d2040a88100000010d2893181000000095883c3c10000000d20457e01000000062d6e3101000000095887cb0100000003bd031e01000000095883c3c100000003bcffe50100000003bd031e01000000000000000,0x20,4⟩,
  ⟨⟨[0,0,1,1,7,5,2,95],⟨[0,1],[]⟩⟩,[(33984,.height 7),(13678,.vote 4 6),(2306,.vote 5 6),(6899,.successor 1),(5519,.nested 4 5),(25706,.both 5 6),(11908,.successor 6)],0x10000002035e319810000001ba43b86610000001b2382fb2100000017701bdaa10000001ce011da81000000192ca44d5100000018abedb8e100000014f884a19100000013bcbd47d100000010f69b2b0100000011451b1a610000000ecd7dd6c10000000ecd85d8210000000c55e9c30100000009de5aa9510000000766c370410000002129b3a5a10000001bd2a5d3a100000016922fe1210000001738c2c141000000123f3cd6a10000001072b247610000000c56066cd10000000bcbd5b2a100000008f18c44810000000766cc5c0100000004ef32e80100000004ef38a241000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,5,2,103],⟨[0,1],[]⟩⟩,[(5436,.height 3),(40832,.height 7),(17485,.gap 3 6),(18337,.nested 4 6),(17911,.successor 6)],0x10000002d4164988100000025920f82c10000001eee0f50c10000001ebd5197e100000018745802a1000000199dc5ac4100000014969568c1000000147e370181000000147e3358010000000a3f19ac010000001b83b341810000001c2d8b2ce1000000112c3959810000001113daf2410000001113d5740100000007af5341010000002ab19e2d8100000023024917c10000001c2d8b2ce10000001633699d010000001113daf2410000001113d5740100000007af534101000000170dff41410000000ccee4aae10000000ccee01701000000051f8cd6010000000ccee4aae1000000051f907f81000000051f8cd601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,5,2,111],⟨[0,1],[]⟩⟩,[(45322,.height 7),(11533,.vote 4 6),(20057,.gap 4 6),(8706,.nested 4 6),(14382,.successor 6)],0x10000002cf3bfe30100000026095591810000002255d96a810000001f1eeb400100000024de2db4c100000022941e94010000001ee0a26d010000001ba9b44281000000114a169d010000000dd4df9f810000001ee0a26d010000001ba9b442810000001b6b6b6f8100000018347d45010000000dd4df9f810000000a5fa8a201000000297e594a010000002293f64b810000001ba9934d010000001df7ae3201000000170d4b33810000000dd4cd50010000000a5f99fc01000000170d4b33810000001149f77c410000000a5f99fc0100000006ea66a80100000006ea5f5501000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,0,1,1,7,5,2,119],⟨[0,1],[]⟩⟩,[(40998,.height 7),(404,.vote 4 6),(5801,.successor 1),(23400,.gap 3 6),(11798,.gap 4 6),(17599,.successor 6)],0x100000024f85b5dc10000001f11d9e9c10000001be15634010000001a84cae881000000149fd237610000001344d701c1000000116b79fa010000000f95f6aa0100000014eba9ce010000000a75cd940100000018eecc950100000017e75783810000000e78f05b010000000c87104d01000000116f17450100000007d85a2f01000000255613ad010000001ec99a6e01000000195d81a58100000011b0a7f0010000000dc1a96901000000116f17450100000007d85a2f010000001482b13f010000000a7b7073010000000d13534881000000053ae6ca01000000053af57001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,5,2,127],⟨[0,1],[]⟩⟩,[(31837,.height 7),(67764,.vote 4 6),(399,.vote 5 6)],0x10000002005c65f010000001c76e938010000001c76e9380100000018e80c11010000001c76e9380100000018e80c110100000018e80c110100000015592eea0100000011db714e810000000e4c94278100000018e80c110100000015592eea0100000015592eea0100000011ca51c3010000000e3b749c010000000aac97750100000018e80c110100000015592eea0100000011ca51c30100000011ca51c3010000000e3b749c010000000e3b749c010000000aac9775010000000e3b749c010000000aac9775010000000aac977501000000071dba4e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,5,3,2],⟨[0,1],[]⟩⟩,[(12428,.height 7),(23700,.vote 4 5),(24134,.vote 5 6),(14097,.vote 6 7),(3289,.both 3 4),(5263,.nested 4 5),(8192,.both 5 6),(8897,.nested 6 7)],0x10000000d150dc9210000000b89fe11b10000000b4d57f2310000000a42b2277100000009a4b65a5100000008fd1a3cd100000008c91e21d100000007e48eb7a100000006b56d740100000004bc520b0100000006a0bf6df100000005eb6451e10000000471d291f100000003f249cac100000003f23c0f21000000025e283381000000064a96e5d100000005eb6149a1000000046f85d7c100000003f24743e1000000038d3120f100000001f91f2201000000038d3977a100000001f92614e100000001f918594100000000ca0ba20100000008bdcdce210000000797c3e7b100000006b57dce71000000056fe5e3d100000004bc602fa100000003f244bd01000000025e2f2501000000038d416be100000001f92cb5c100000001f91efa2100000000ca10ef81000000046f8029b100000003f242883100000002acaa9d91000000025e2d612100000001f91a664100000000ca0d460100000001f921593100000000ca12d52100000000ca07d8a1000000000000000,0x6039cc76b2400000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,5,3,3],⟨[0,1],[]⟩⟩,[(11524,.height 7),(198,.vote 3 4),(23562,.vote 4 5),(24600,.vote 5 6),(16340,.vote 6 7),(3050,.both 3 4),(4880,.nested 4 5),(7596,.both 5 6),(8250,.nested 6 7)],0x10000000bb11b74410000000ab8cc6ba10000000a808e3a21000000098c25072100000008f11fb7210000000855b6f821000000082581a921000000075194cac1000000063889b0f10000000464260081000000062bad3b010000000585a51381000000041f04051100000003a8c4e27100000003a8c4e271000000023210c28100000005d56221b10000000585a0d041000000041ce04b4100000003a8c15511000000034b11ffa100000001d45f106100000003538e69c100000001d45caa5100000001d45caa5100000000bb56fc010000000710197fa100000006411d9921000000050aaf8a21000000046438dac100000003a8d93ef10000000232210c810000000353a01f8100000001d46b6c7100000001d46b6c7100000000bb62ca8100000004228e55a100000003b143d461000000027ad5c5610000000232107b4100000001d46244b100000000bb5b778100000001dcdf29a100000000bb598c4100000000bb598c41000000000000000,0x1a81ce61cac900000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,0,1,1,7,5,3,5],⟨[0,1],[]⟩⟩,[(111,.height 3),(10456,.height 7),(26116,.vote 1 2),(877,.vote 3 4),(14608,.vote 4 5),(16481,.vote 5 6),(6342,.vote 6 7),(3619,.both 1 2),(2530,.both 3 4),(4137,.nested 4 5),(6488,.both 5 6),(8234,.both 6 7)],0x100000008d23242b100000008374d13610000000a789d7bf1000000085cf246810000000835ed23c10000000651f4c201000000082b4c4b810000000651f64f81000000055f3af9d100000003cac7844100000006b165847100000004e2fe362100000004b15c4da10000000328ee3e210000000328e9aa4100000001e55edbc1000000041b91784100000004e30889e100000002d80bea210000000328f6d94100000002d8048dc100000001947b5e9100000002fd98fee100000001946f3ac100000001946aa6e100000000a1c60c41000000074fbf3eb10000000584f70f61000000055351146100000003cade1e81000000032905cef100000001e5755f81000000047b30599100000002fdac116100000002cc0a28e100000001947f1f8100000001947a8ba100000000a1d2c341000000034e95640100000001e565d4c1000000019476e6d100000000a1cfd90100000001ba0dc58100000000a1c622c100000000a1c27941000000000000000,0xc00843361928008000000045200000008030cd8d10000000000,8⟩,
  ⟨⟨[0,0,1,1,7,5,3,7],⟨[0,1],[]⟩⟩,[(8262,.height 7),(31441,.vote 1 2),(1202,.vote 3 4),(14366,.vote 4 5),(19818,.vote 5 6),(7855,.vote 6 7),(2070,.both 3 4),(3312,.nested 4 5),(5155,.both 5 6),(6519,.both 6 7)],0x10000000814c0b901000000074546d601000000075c90b01100000006a8815ca100000006eee571e1000000058c9651e100000005a08c7a8100000004f7798dc10000000438c2aa3100000002fae2f981000000046edad0b100000003ed3771c100000002e5422c41000000027bc0dff1000000027bc0dff1000000017d73590100000004585c1cb100000003ed2ea4f100000002d1439b91000000027bb98a91000000023c29c501000000013ddcc8d1000000026fc4e251000000013de16861000000013de16861000000007f26f961000000046c51fa7100000002fadda841000000027bba4161000000017d6e0d61000000026fc285a1000000013ddf7081000000013ddf7081000000007f25664100000002af4f1491000000017d6d7581000000013ddcc1c1000000007f2340e1000000017176f261000000007f26f3c1000000007f26f3c1000000000000000,0x100008ed1d58c20018000000000041a9c000000000010030768ed630802800000400000,8⟩,
  ⟨⟨[0,0,1,1,7,5,3,9],⟨[0,1],[]⟩⟩,[(7924,.height 7),(28381,.vote 1 2),(5940,.vote 3 4),(17075,.vote 4 5),(21522,.vote 5 6),(7337,.vote 6 7),(179,.successor 3),(1918,.nested 4 5),(4021,.both 5 6),(5704,.both 6 7)],0x100000008b6055a0100000007ece2899100000007f0e84d910000000756d5edc1000000082568b32100000006523f48210000000655b1f021000000056a63e6a1000000037ddac3e10000000341fac961000000044df1134100000003a384e0a1000000035d9bbe1100000002b6ed29a100000001e22268a100000001a2c14d2100000004215492310000000406fc3d710000000336ab741100000002b2913c5100000001cbdeba31000000015b870e610000000226a00a01000000015b73f30100000000cfa8f781000000008cc6bb01000000051f23aea100000003d8c0fea100000003dc33a6a1000000033748faa1000000019ba6986100000001b7478d110000000156fc5621000000008933d72100000001f88b8db1000000019bad754100000000893eea2100000000892fa101000000000000000,0x600000a5999a661220080e000000000000c0041a9942000000000300064b9cd74cc92201020000100610000000400309000000002,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,0,1,1,7,5,3,11],⟨[0,1],[]⟩⟩,[(7038,.height 7),(28115,.vote 1 2),(6234,.vote 3 4),(17010,.vote 4 5),(22598,.vote 5 6),(8891,.vote 6 7),(1666,.nested 4 5),(3493,.both 5 6),(4955,.both 6 7)],0x100000007f6ccab21000000073f34a121000000073f396a2100000006c7cd4b2100000007604d492100000005cd95952100000005bbbcf46100000004fb4d6ac10000000311309c110000000309b163c100000003d8b202310000000343b58281000000030cd3ef01000000028802217100000001ab94cdf1000000018f3ebbc1000000039f4fd6a100000003886c09e100000002e542c061000000026e11d1e1000000019b41b671000000014413c50100000001e71be5710000000143fd259100000000bd3477f1000000008c078be10000000357739fb100000002cb2f3b4100000001659ac0210000000129ef43c100000000772fa40100000001b64ce1b10000000165a04f4100000000773b78210000000077295f01000000000000000,0x3100025739ad3309100403800000000000300141a9a5080000000000003000d31739aed398698804080000002004000000,9⟩,
  ⟨⟨[0,0,1,1,7,5,3,13],⟨[0,1],[]⟩⟩,[(8299,.height 7),(29229,.vote 1 2),(6206,.vote 3 4),(16867,.vote 4 5),(20394,.vote 5 6),(6618,.vote 6 7),(189,.successor 3),(2010,.nested 4 5),(4212,.both 5 6),(5976,.both 6 7)],0x1000000091a9044810000000847f55c4100000008505ee2c100000007aec78201000000085539a50100000006852ad10100000006a1eba80100000005ab83d28100000003a81e09010000000369022081000000048222fc0100000003cf9f8b210000000386177ee100000002d78b09a100000001f8e18d0100000001b644a18100000004a06754c10000000437c5f2c10000000364ce0d8100000002d30b7cc100000001e16d12c1000000016bb1cc610000000240c65101000000016bc29b8100000000d95bd18100000000933de301000000040b552a81000000035e8c468100000001af48778100000001cc5dd5e10000000167705221000000008fc8db8100000001af31b401000000008fb6c081000000008fc43301000000000000000,0x4000433334c848800c00000004086a482000000010190e6cd3448800000000000,8⟩,
  ⟨⟨[0,0,1,1,7,5,3,15],⟨[0,1],[]⟩⟩,[(7445,.height 7),(28907,.vote 1 2),(5931,.vote 3 4),(17249,.vote 4 5),(21936,.vote 5 6),(7588,.vote 6 7),(100,.successor 3),(1787,.nested 4 5),(3745,.both 5 6),(5312,.both 6 7)],0x1000000084294e40100000007837c28d100000007873ea01100000006ff4f2c610000000792fbaf6100000005eeb2e96100000005f1ebe1e10000000529569ea10000000343f42fe1000000031f4f08e1000000040bca5261000000036ee90f610000000322d41391000000029a23ae2100000001c4a314a100000001951865a1000000042b20203100000003c3e823f100000003120f77a1000000028c93e1b100000001b1328c71000000014d1288010000000204a61341000000014d1b8ca100000000c51bb501000000008aab7e0100000002fea8a6a1000000017f4c8ee1000000013f76f321000000007fc169a1000000017f6469c1000000007fc9bba1000000007fd0f281000000000000000,0x18014b3334cc244000e00000000040819264804000000000c0622e733b5993220020000008000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,0,1,1,7,5,3,23],⟨[0,1],[]⟩⟩,[(3675,.height 6),(3675,.height 7),(27999,.vote 1 2),(3051,.vote 3 4),(16193,.vote 4 5),(29259,.vote 5 6),(12473,.vote 6 7),(1838,.both 3 4),(1838,.both 5 6)],0x10000000834745fe10000000769e644a10000000769e644a100000006df866d8100000006f144a32100000005b5de732100000005b5de7321000000051c08ce8100000005145c8dc100000003c971ea410000000321dee301000000029d6f3841000000021d0f068100000001bbacbf410000000327e5086100000002156a18c10000000398d6bfa10000000346e2f2e10000000255a702e100000001f43d68a1000000028e21b3410000000193fbabf100000001bbbb654100000000d9fc95c10000000193fbabf100000000d249020100000002345d06c1000000015296e441000000011a2e83610000000070d814c1000000011a40d2e10000000070e6bac10000000070e6bac1000000000000000,0x4030308c000c4800000000000000c2018000000000000000018403830200c4000000000400000000000020000000000000002,8⟩,
  ⟨⟨[0,0,1,1,7,5,3,31],⟨[0,1],[]⟩⟩,[(4457,.height 6),(2392,.height 7),(24767,.vote 1 2),(5211,.vote 3 4),(23527,.vote 4 5),(27687,.vote 5 6),(9730,.vote 6 7),(2229,.both 5 6)],0x100000007b3f9b40100000006f4b6111100000006f4b61111000000066a8f6ae1000000071bc33da10000000593dc17a10000000593dc17a100000004cfe884a10000000379b126610000000335419e6100000002cf069ec10000000245b0ee21000000025e88341100000001df0a402100000001df0a4021000000019a9ab82100000003ab8a6841000000033565017100000002a31ffa4100000002239ab35100000001c84f253100000001563ce1a100000001562da80100000000cd4e980100000000cd4e98010000000088df1001000000019aa46e610000000088dc98210000000088eb3e21000000000000000,0x20519e4d33869880003800000000000001004c9da70000000000000010a0e72699869880080000000008000000,9⟩,
  ⟨⟨[0,0,1,1,7,5,3,37],⟨[0,1],[]⟩⟩,[(6878,.height 6),(13284,.height 7),(43090,.vote 4 5),(16247,.vote 5 6),(6407,.both 3 4),(10251,.nested 4 5),(3844,.successor 5)],0x1000000121db0e3a10000000fea5312510000001196056d910000000ee3f7df910000000db60c11110000000bd0dd37f10000000d3f7618710000000b0c1a1be10000000a1e384411000000066f7dd0010000000e49e041d10000000bc371263100000009ea5f6d1100000007c6e65cd100000007c6ebdb11000000048f27810100000008bdad695100000008bdb80f9100000005aa9d67f100000005aaa245e10000000581886811000000029795ee0100000007c6e47be1000000048f215c51000000048f25f031000000021c29400100000008e9d0f6f100000006eafe89e100000005467d12e100000003d7e1bd5100000003d7e6513100000001898ff40100000003d7e02c9100000001898b09e100000001898eb361000000000000000,0x70000323b132000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,3,39],⟨[0,1],[]⟩⟩,[(6669,.height 6),(12881,.height 7),(43987,.vote 4 5),(16584,.vote 5 6),(6212,.both 3 4),(9940,.nested 4 5),(3727,.successor 5)],0x10000001190e0bb810000000f6e9c5cc1000000110d4e78c10000000e703225c10000000d4b84a6410000000b750d32410000000cd8814a410000000ab63ceb8100000009cf835bc1000000063d73c1010000000e6e9a4c010000000b68139ac100000009f3f22681000000078a8dc5c1000000078a77ccc1000000046bbfc8810000000879d236c10000000879c86dc1000000057ea37a41000000057ea06a810000000556b411c1000000028371ae01000000078a849681000000046bca70a1000000046bb82121000000020bcbcc0100000006b53a898100000003ba0cbb2100000003b9fa6ba1000000017d9a6e0100000003ba0513c1000000017da2f481000000017d944e81000000000000000,0x6000064762320000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,0,1,1,7,5,3,45],⟨[0,1],[]⟩⟩,[(6923,.height 6),(9692,.height 7),(11147,.vote 3 4),(46285,.vote 4 5),(17646,.vote 5 6),(5538,.nested 4 5),(2769,.successor 5)],0x1000000113c4c57010000000f60f072010000001076371c810000000ea2794a410000000e503bd2c10000000c39755b810000000d271fa4810000000ad4ee9b0100000007bcafaa0100000006308c88010000000bf747286100000009ccc8890100000009173f4c9100000006f6931c810000000528751c0100000003de57d50100000008337d7b810000000871ecc2410000000608e8d381000000056a73a4010000000318464401000000025234b30100000006307a388100000003de4ead41000000025234b301000000018c232201000000056a6e25c100000003de4ead41000000018c232201000000018c1bcf01000000000000000,0x38000191d926887000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,3,47],⟨[0,1],[]⟩⟩,[(6774,.height 6),(9484,.height 7),(11378,.vote 3 4),(47639,.vote 4 5),(16596,.vote 5 6),(5419,.nested 4 5),(2710,.successor 5)],0x100000010eafa78010000000f19d5520100000010292f43410000000e6635bd210000000e0185fb610000000bf63b46410000000cded182c10000000a99613e81000000079220e381000000060e80b6010000000bddef2e810000000996d447810000000915a3c50100000006d03ad3c1000000050c09b80100000003c9074a01000000080676fe41000000085401750100000005e7c93641000000054cbd708100000003074b57810000000245796c01000000060e68e84100000003c902b62100000002456ac60100000001839c840100000003c902b62100000001839c8401000000018398da81000000000000000,0x1e000019976a4d24380000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,5,3,55],⟨[0,1],[]⟩⟩,[(4855,.height 6),(9294,.height 7),(12007,.vote 1 2),(53977,.vote 4 5),(15428,.vote 5 6),(4439,.wait 3 4 3)],0x10000000d7f699e410000000bf684e4610000000bf684e4610000000ab06c80d10000000b414019010000000915a3c5010000000915a3c50100000007ffd59b0100000008b122c66100000005d439470100000007e95ea3610000000676f508d1000000055d28520100000004475a2801000000065f28ab6100000003f403ed8100000006ea0cfb41000000065933d8d100000004be6b1d010000000433840801000000056fb84861000000031db5de010000000447627761000000021fb5740100000003f40ada510000000213ce940100000002b68a55d10000000115ce2a010000000115d3b441000000000000000,0x30a0000000000000000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,5,3,63],⟨[0,1],[]⟩⟩,[(5905,.height 6),(5905,.height 7),(15872,.vote 1 2),(8075,.vote 3 4),(43813,.vote 4 5),(20431,.vote 5 6)],0x10000000cc80247010000000b761f41010000000b761f41010000000a8f1830010000000be0fb3601000000093d352a01000000093d352a0100000007eb52240100000006996f1e0100000005478c1801000000070a102001000000059c04d98100000005b82d1a0100000004664a140100000004664a1401000000034cb78f0100000005478c1801000000049e9a950100000003f5a91201000000034cb78f0100000002a3c60c0100000001fad48901000000034cb78f0100000001fad4890100000001fad489010000000151e306010000000151e30601000000000000000,0xc10c00000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,3,67],⟨[0,1],[]⟩⟩,[(7459,.height 3),(30649,.height 7),(2425,.successor 1),(7534,.gap 3 6),(10736,.nested 4 5),(1573,.gap 4 6),(23967,.both 5 6),(15656,.successor 6)],0x100000020e5e6a5910000001edb52acc1000000184de2feb100000019ff0072b100000013f598b17100000015840587e1000000119a1481a100000011c0f1ade1000000126e64c1610000000b2b9f7501000000119a1abd4100000011c0f978710000000ae64ab1410000000aa0e658710000000b2ba8ce710000000506d5cd610000001bad22274100000017754d41a10000001291f978d10000000f148ac1910000000f148ac1910000000860bc44710000000f14941b010000000860c40f010000000860c40f010000000359e806010000001291f978d10000000f148ac1910000000abc4074410000000860bc44710000000860bc44710000000359e1ca610000000860c40f010000000359e806010000000359e80601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,5,3,71],⟨[0,1],[]⟩⟩,[(7924,.height 3),(30322,.height 7),(2061,.successor 1),(7134,.gap 3 6),(12047,.nested 4 5),(25249,.both 5 6),(15264,.successor 6)],0x10000002131aa99110000001f1034e9e10000001873ca06010000001a3c4b121100000013ffa319d100000015aaab497100000011b884e9e100000011efae5bb100000012830aa9910000000b381f3e0100000011b887d24100000011efb1fe310000000afd3c7dc10000000ac245a7510000000b38239a91000000050c7bffa10000001cc22a48c1000000178f6f5731000000131b4b2a210000000f255ce4310000000f254c6971000000086a0ccb810000000f256140c1000000086a1e29a1000000086a106e01000000035da02c010000000f255ce431000000086a1a8721000000086a0ccb81000000035d9d43a1000000086a1e29a1000000035dab2881000000035da02c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,5,3,75],⟨[0,1],[]⟩⟩,[(39770,.height 7),(1280,.vote 4 6),(20590,.gap 4 6),(19180,.both 5 6),(19180,.successor 6)],0x10000002458475641000000223386d8010000001b9cf917a10000001b9cf426010000001d1e482ac10000001fe6722b2100000018d4c92881000000194fdf79210000001268a075610000000f57308c010000001268a664210000001268a469e10000000fa07675010000000fa0747ac1000000093451b66100000006e73d09810000001fe67e08a1000000194fe95c610000001aaef6c2c100000014b5bd0b410000000f573529410000000b816760610000000f573b18010000000b816c520100000006e740fe01000000049a2b54010000000fcae662a10000000b81676061000000049a275f81000000049a2b5401000000000000000,0x200,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,0,1,1,7,5,3,79],⟨[0,1],[]⟩⟩,[(38714,.height 7),(5034,.nested 4 5),(14255,.gap 4 6),(23830,.both 5 6),(18167,.successor 6)],0x100000023df85176100000021c5c6c6410000001bd6630f510000001b8e676ac10000001cc41047e10000001f79ea33d100000018c690694100000019428ad851000000125eedd2b10000000f4f1b36010000001282eb9491000000125eedbff10000000f7318ee810000000f4f1b19e1000000092f74233100000006e39790c10000001f79d4029100000019427859f10000001ae2223ec100000014aac696210000000f4f1294a10000000b7b4edc310000000f4f1278810000000b7b4ec4c100000006e3902b010000000497b572010000000b7b5803f10000000497bcd7c10000000497bcc501000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,5,3,87],⟨[0,1],[]⟩⟩,[(31653,.height 7),(3084,.vote 4 6),(11846,.both 1 2),(15545,.gap 3 6),(3770,.nested 4 5),(17993,.both 5 6),(16108,.successor 6)],0x100000019cfe3490100000019a4ce3b3100000017e439e251000000182a4ce45100000011751feda100000011203d22d100000010f1422ed10000001015827491000000131c4f74510000000b950c2b0100000010f13b123100000010157990d100000009fe4b257100000008c86f19810000000b950180110000000536440da1000000165edcde21000000151809e8110000000dda52e2610000000ccf9bc2710000000fa2c17df100000008afc3cac10000000ccf9117810000000643e3b40100000008afbae70100000003797df60100000008afc3cac100000003798512a100000003797df601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,5,3,95],⟨[0,1],[]⟩⟩,[(33714,.height 7),(73,.vote 4 6),(10499,.vote 5 6),(1439,.both 1 2),(11358,.nested 4 5),(29330,.both 5 6),(13587,.successor 6)],0x10000001fd7b143510000001e01ba2421000000197b115d410000001955f62d4100000019b87905a10000001bc1e47cd100000016a2ea3b3100000017162085f100000011feb764110000000fbee1bcc1000000107bb6d8a10000001004e228e10000000da38fb6910000000cf9f3b55100000008ff55b79100000006bf8010410000001bc1ef41110000001716297ed1000000175e8b13a100000012b2c551610000000efefc42e10000000b3f3e94110000000cf6d6314100000009ebe6d80100000006bf83a701000000047fad1a01000000047fb82941000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,5,3,103],⟨[0,1],[]⟩⟩,[(1962,.height 3),(40392,.height 7),(19215,.gap 3 6),(11367,.gap 4 6),(7848,.nested 4 6),(19215,.successor 6)],0x100000025141a070100000022b6390c010000001c668bc4010000001c668bc401000000167bd9508100000017aac9ce0100000012ef07d80100000012ef07d80100000012ef07d801000000097783ec01000000193eb520010000001a08aac9010000000fc73134010000000fc73134010000000fc73134010000000719a2f10100000020585811010000001a08aac9010000001482f32a010000000fc73134010000000fc73134010000000719a2f101000000154ce8d3010000000bd564e7010000000bd564e70100000004bbc1f6010000000bd564e70100000004bbc1f60100000004bbc1f601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,5,3,111],⟨[0,1],[]⟩⟩,[(40289,.height 7),(10540,.vote 4 6),(13033,.nested 4 5),(12249,.gap 4 6),(12141,.both 5 6),(11749,.successor 6)],0x1000000253f8c02d100000022288aac610000002042b273e10000001cb4f11d2100000021958a17210000001ef7feced10000001d122696510000001984653f910000000ff2bdfd610000000cc2321fd10000001d1217f1b1000000198459448100000019e18d68f10000001653cebbc10000000cc22b77e10000000991a0ef210000001ef7f02a3100000019845944810000001ab7354a4100000015439e64910000000cc22b77e10000000991a0ef210000001543982e410000000ff2b297e100000009919b9c0100000006611268010000000661161181000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,5,3,119],⟨[0,1],[]⟩⟩,[(36612,.height 7),(11370,.vote 4 6),(5802,.successor 1),(21207,.gap 3 6),(9604,.gap 4 6),(15405,.successor 6)],0x10000001d598240810000001ba0c4a9810000001a7ec8d2810000001793c922010000001398f2610100000011dd54b4810000001103d5fe810000000f11d8a48100000012f5c4b281000000097ae0848100000018200fc70100000015351016810000000ea51cf3010000000cb31f99010000000fccd8f501000000071c2779010000001b3be23f0100000016a38d7fc10000000f9b63d3010000000c29e152010000000fccea0c01000000071c361f01000000124e0ce8010000000941c1b7010000000bd9af890100000004bd796a0100000004bd796a01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,5,3,127],⟨[0,1],[]⟩⟩,[(29398,.height 7),(60484,.vote 4 6),(10118,.vote 5 6)],0x10000001d91c072010000001a48ab10010000001a48ab100100000016ff95ae010000001a48ab100100000016ff95ae0100000016ff95ae0100000013b6804c01000000121fa295010000000ed68d330100000016ff95ae0100000013b6804c0100000013b6804c01000000106d6aea010000000d2455880100000009db40260100000013b6804c01000000106d6aea01000000106d6aea010000000d245588010000000d2455880100000009db4026010000000d2455880100000009db40260100000009db40260100000006922ac401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,5,5],⟨[0,1],[]⟩⟩,[(9553,.height 6),(25237,.vote 1 2),(3049,.vote 3 4),(26006,.vote 4 5),(28962,.vote 5 6),(102,.both 1 2),(1496,.both 3 4),(2394,.nested 4 5),(3200,.nested 5 6)],0x100000008eb65ad8100000007e05cbce1000000084b5736610000000746af24c100000007da1c2b41000000060c3a11c10000000667ec30c10000000556476c0100000004469ead010000000332f07001000000034cf83d21000000031f130341000000025146408100000002235daa0100000002234f0401000000016b858601000000028348578100000002276d0f01000000016f98dbc10000000113b6da0100000000e5bcabc1000000005be564010000000141a579810000000113bce3010000000089db61c1000000005bec1201000000005be4bf01000000000000000,0xfbcc100000b5a0002fb9880180070002,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,0,1,1,7,5,7,2],⟨[0,1],[]⟩⟩,[(10524,.height 7),(13504,.vote 1 2),(288,.vote 3 4),(20285,.vote 4 5),(17990,.vote 5 6),(15696,.vote 6 7),(2786,.both 3 4),(4457,.nested 4 5),(6937,.both 5 6),(7534,.nested 6 7)],0x10000000b08bb3d8100000009ab9bc8a1000000099a4b02f100000008bca17ec1000000093a12fe61000000077f4d6261000000077075dd8100000006aef100e100000005ae5b4c61000000040291e1e100000005a61a9631000000050fa0cb7100000003c373b1c10000000357794a710000000357870611000000020149e5a1000000050f92f0e100000003576dbf010000000301f4ccd100000001abb6ae41000000030e54310100000001abb9747100000001abc7301100000000ab16d401000000075bbdaf81000000065429a4a100000005babac4c1000000047d66a861000000040295b0e100000003578b666100000002014d65e1000000030e5c4f7100000001abc0387100000001abcdf41100000000ab1c3da10000000363d7ed11000000020140f80100000001abc4cc5100000000ab14eaa100000001b823a28100000000ab1722c100000000ab221f41000000000000000,0x10864c8c5080000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,7,3],⟨[0,1],[]⟩⟩,[(10163,.height 7),(19376,.vote 1 2),(431,.vote 3 4),(18688,.vote 4 5),(17279,.vote 5 6),(13095,.vote 6 7),(2690,.both 3 4),(4304,.nested 4 5),(6699,.both 5 6),(7275,.nested 6 7)],0x10000000a44264141000000095b134021000000094a5c6811000000087679fda100000008e91f1de1000000073d8357e1000000072f2fc34100000006744a0c21000000057c75385100000003df6166a100000005797308f100000004e9c48bd100000003a27829b1000000033a2e3981000000033a2e398100000001efb5446100000004e9bc56e1000000033a2762c100000002e78f21b1000000019d164d5100000002fa15ad41000000019d1c8011000000019d1c801100000000a540b0010000000620cfd021000000058ed6e5a10000000455e03fe100000003df474c21000000033a12d05100000001ef9f56a100000002fa027bd1000000019d0c8181000000019d0c818100000000a533e461000000034ca1465100000001efab9f01000000019d11156100000000a5378de100000001af9663a100000000a53c834100000000a53c8341000000000000000,0x10d432880000000000000000000800000,6⟩,
  ⟨⟨[0,0,1,1,7,5,7,5],⟨[0,1],[]⟩⟩,[(2803,.height 3),(12462,.height 7),(25187,.vote 1 2),(11502,.vote 4 5),(12473,.vote 5 6),(6695,.vote 6 7),(8095,.both 1 2),(1041,.both 3 4),(3908,.nested 4 5),(7292,.both 5 6),(8541,.nested 6 7)],0x10000000a5da75af100000009a3bae3f10000000f8afd26610000000b645293510000000ab4a428b100000007e30939f10000000c523008f100000008c35511a10000000772d9ad61000000054204d9810000000a3f29a4c100000006928f3b6100000007806b96510000000461b747c10000000461b747c100000002a10a0701000000069272ee6100000004619fb24100000003f17edbb10000000230d44d6100000003f18af9e10000000230de66810000000230de668100000000e05c86010000000b292e88610000000772b2385100000008608fadf10000000541e2f9a1000000046195d86100000002a0ef4781000000072de5cfc100000003f179a96100000004df5604510000000230cff8c10000000230cff8c100000000e050fb01000000046196c9d100000002a0f008a10000000230cb64e100000000e04d51810000000230d57e1100000000e05565a100000000e05565a1000000000000000,0xa10aa200002000241600000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,0,1,1,7,5,7,7],⟨[0,1],[]⟩⟩,[(10524,.height 7),(27668,.vote 1 2),(478,.vote 3 4),(14444,.vote 4 5),(12259,.vote 5 6),(7788,.vote 6 7),(5125,.both 1 2),(2786,.both 3 4),(4457,.nested 4 5),(6937,.both 5 6),(7534,.nested 6 7)],0x100000007e3dccb31000000075a0810e10000000b0f0197c100000008c4c8e5c100000007e9b511c10000000603d3b18100000008ab44fda100000006aef100e100000005ae5b4c61000000040291e1e1000000070e6127910000000517c8327100000004fe42d1e10000000357794a710000000357870611000000020149e5a10000000517ba57e100000003576dbf010000000301f4ccd100000001abb6ae4100000003167b980100000001abb9747100000001abc7301100000000ab16d40100000005c2e22bc1000000040295b0e100000003578b666100000002014d65e1000000031683b67100000001abc0387100000001abcdf41100000000ab1c3da1000000036bff5411000000020140f80100000001abc4cc5100000000ab14eaa100000001c04b098100000000ab1722c100000000ab221f41000000000000000,0x86052c20800000008000004252c2100000000,7⟩,
  ⟨⟨[0,0,1,1,7,5,7,9],⟨[0,1],[]⟩⟩,[(3212,.height 6),(5839,.height 7),(28471,.vote 1 2),(6905,.vote 3 4),(19073,.vote 4 5),(17734,.vote 5 6),(9067,.vote 6 7),(2091,.nested 4 5),(4383,.both 5 6),(3225,.both 6 7)],0x100000009af2b166100000008ac37956100000008e49ecd110000000831c013910000000902e323c100000006ef6be721000000071fc46001000000060ddc22c100000003d2ee21b100000003aa0d324100000004d0ba0db10000000405dfc28100000003d4d1d581000000030db4347100000002123ec65100000001dbcd9c410000000468954ae100000002fcd44c5100000001fba2d8510000000186e694c1000000025d0b05910000000186df3f6100000000e724a35100000000a3233ea10000000581a14b5100000004114d4d510000000441a5c63100000003814f284100000001c0a3766100000001eb6819a10000000175dc17e10000000095871f0100000001c0b9cb41000000009595386100000000958f5a81000000000000000,0x1000233332a941030000000004009241000000001802466cd32a5000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,5,7,11],⟨[0,1],[]⟩⟩,[(7470,.height 7),(26889,.vote 1 2),(6632,.vote 3 4),(19255,.vote 4 5),(18291,.vote 5 6),(10829,.vote 6 7),(1752,.nested 4 5),(3672,.both 5 6),(5210,.both 6 7)],0x1000000085f01a241000000078949b84100000007b4e4956100000007366d7f3100000007b21b5bc10000000606ab87c1000000061943a481000000054ced1ec1000000034798b8a1000000033db77c4100000004187d8d110000000379cd97f1000000034119c87100000002b36a823100000001cb9c906100000001abd1edc100000003bcc9d5a10000000292f1ec5100000001b7a6b4010000000159abb49100000002063719210000000159adaed100000000cceee72100000000973ade41000000035e229fa100000002f001a5c1000000017806e1810000000139575691000000007d5c31410000000177ed1201000000007d4e7f01000000007d501401000000000000000,0xc0044ccc5594020300000000010042a482000000000060091999b347660c0008000000800000,8⟩,
  ⟨⟨[0,0,1,1,7,5,7,13],⟨[0,1],[]⟩⟩,[(6053,.height 6),(3823,.height 7),(30089,.vote 1 2),(6835,.vote 3 4),(19353,.vote 4 5),(18020,.vote 5 6),(7870,.vote 6 7),(2240,.nested 4 5),(4695,.both 5 6),(1022,.both 6 7)],0x10000000a3ca559610000000922175d61000000095f3a7971000000088e2870d1000000097b3c8a010000000746209201000000077e36f6210000000653a36a210000000413ca0f0100000003ce65c9e10000000522d24d91000000044015ecc10000000406746551000000032bfd4401000000023310678100000001e95fc9a100000004b3e1903100000003268ae3e1000000021908fb910000000195fe512100000002831aa5610000000195fcce7100000000f28f956100000000a4929ec10000000499a32bc100000003c158ef2100000001e0adeda10000000218bc891100000001908eb72100000000a03a8c2100000001e0a94ac100000000a038d56100000000a037a001000000000000000,0x4019b34d2500200000101248200000002048cd9a66a50000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,0,1,1,7,5,7,15],⟨[0,1],[]⟩⟩,[(1070,.height 6),(7132,.height 7),(28515,.vote 1 2),(6341,.vote 3 4),(19452,.vote 4 5),(18339,.vote 5 6),(8465,.vote 6 7),(1925,.nested 4 5),(4034,.both 5 6),(4726,.both 6 7)],0x100000008f3ce76a100000008092538a1000000083d10d48100000007a24af931000000083d88d34100000006683657410000000694b7260100000005b0296c010000000388c39f2100000003759e4a81000000046fca50d100000003bf21e6810000000381cac86100000002e20f750100000001ebc896e100000001c4c2f68100000004126aac0100000002c9274db100000001d81da8610000000170fd8c410000000230a9dda100000001710b4c9100000000d8725be1000000009d8c6fc10000000339f7ad01000000019cf8fb410000000158305da10000000089aa1701000000019cf968010000000089a4cd410000000089afcd81000000000000000,0x60066663228880060000000402a48200000001024666699a6986000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,5,7,23],⟨[0,1],[]⟩⟩,[(3872,.height 6),(3872,.height 7),(27451,.vote 1 2),(5489,.vote 3 4),(19740,.vote 4 5),(23722,.vote 5 6),(11980,.vote 6 7),(1936,.both 3 4),(1936,.both 5 6)],0x10000000898e5e20100000007bf69570100000007cfb22b01000000073de2240100000007487d8d0100000005fc276d0100000006044bd701000000056232fc01000000055a0e920100000003fd6f9e01000000034cf2680100000002c1625201000000023a2db40100000001d38abe0100000003533259010000000232094a010000000373c40101000000020f00a30100000002b1197e0100000001a9992c8100000001d38abe0100000000e5b32a0100000001a9992c8100000000dd8ec00100000002529af2010000000164c35e0100000001294d79010000000076ebca0100000001294d79010000000076ebca010000000076ebca01000000000000000,0x8832480048610080100000000818000400000001843090124023120004000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,5,7,31],⟨[0,1],[]⟩⟩,[(4178,.height 6),(3024,.height 7),(24869,.vote 1 2),(5399,.vote 3 4),(26255,.vote 4 5),(23350,.vote 5 6),(10836,.vote 6 7),(2089,.both 5 6)],0x100000008376cf54100000007695fef4100000007739fef5100000006e3687a6100000007971a128100000005fb0006810000000603c92b210000000535bc252100000003de943fe100000003880fcfe1000000033e9f90c100000002a780c94100000002becc13510000000230e7eaa10000000230e7eaa100000001da637aa10000000371b43d31000000024459a29100000001fdb587f10000000178b1414100000001b096300100000001038d500100000001038d500100000000ad08e0010000000180f52fe1000000008051baa1000000008051baa1000000000000000,0x182999261a620011800000000000409269800000000001814c92612200800000106000000020c24000000002,8⟩,
  ⟨⟨[0,0,1,1,7,5,7,37],⟨[0,1],[]⟩⟩,[(624,.height 6),(20772,.height 7),(5038,.vote 1 2),(34866,.vote 4 5),(6845,.both 1 2),(7260,.both 3 4),(11616,.nested 4 5),(5808,.successor 5),(7170,.slope 6 7)],0x10000000c4fbf3c310000000acd19ac8100000011839031910000000c8b0abbc10000000ab39bc221000000075129f7e10000000c530443e10000000830227f810000000706ce5c4100000002f63a72010000000dfe41a761000000090f14088100000008cdb7275100000004b42d39e100000004b42d39e100000001384086010000000994d049c10000000618e5038100000005ce8dd641000000029cf6e20100000007d6d38281000000045ae9a9e1000000045ae9a9e100000001bdf9ec010000000bf2b1f80100000007d6d38281000000079ece7841000000045ae9a9e1000000045ae9a9e100000001bdf9ec01000000045ae285c100000001bdf4358100000001bdf43581000000000000000,0xf80e47629000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,5,7,39],⟨[0,1],[]⟩⟩,[(837,.height 6),(19807,.height 7),(7935,.vote 1 2),(34317,.vote 4 5),(6604,.both 1 2),(7005,.both 3 4),(11208,.nested 4 5),(5604,.successor 5),(6683,.slope 6 7)],0x10000000c029fe2610000000a8d8dfcb1000000110791e4310000000c3bccc0d10000000a74ec39110000000730f1a8110000000c05b4fc110000000808110a2100000006e93291b100000002fd2e3b010000000dad39885100000008df33486100000008a91bffd100000004ab780de100000004ab780de1000000014ee1fb01000000093e9e85d100000005e208ef21000000059a5096b100000002857260010000000790514d610000000433bc32e10000000433bc32e100000001ae4c40010000000790514d610000000433bc32e10000000433bc32e100000001ae4c40010000000433b9c5d100000001ae4a4f2100000001ae4a4f21000000000000000,0xf81c9d8a4000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,0,1,1,7,5,7,45],⟨[0,1],[]⟩⟩,[(1133,.height 6),(18214,.height 7),(4752,.vote 1 2),(12094,.vote 3 4),(35921,.vote 4 5),(11285,.wait 1 2 1),(6449,.nested 4 5),(3224,.successor 5),(6928,.slope 6 7)],0x10000000a8b2746c100000009a47f6cc1000000126ab19fa10000000d055a51610000000c66cce58100000007d72fb8c10000000e33f4510100000008bdc36e8100000005234152810000000355fc9b010000000e98ff2d4100000008bdd87d210000000ac2597aa100000005234d396100000003560b41010000000188c2e00100000009af650961000000064e6ead81000000039a8d188100000002b3e8e80100000007352358c1000000048139866100000002b3f78e0100000001cd4fb4010000000910b7926100000004812736e100000001cd410e0100000001cd44b781000000000000000,0x7b4e066d4860000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,5,7,47],⟨[0,1],[]⟩⟩,[(1095,.height 6),(17751,.height 7),(4991,.vote 1 2),(11870,.vote 3 4),(37119,.vote 4 5),(10994,.wait 1 2 1),(6282,.nested 4 5),(3141,.successor 5),(6757,.slope 6 7)],0x10000000a43e47a8100000009633eb68100000011f21942410000000cb1b337c10000000c1355a60100000007a1f32e810000000dd4b727010000000882a3ef0100000004fffe3901000000033eab5e010000000e1c7ed8e10000000882a21a410000000a520f9c4100000004fffc6441000000033eab5e01000000017d58830100000009731dd2c10000000624b44e010000000382b45c0100000002a207450100000007055668810000000463584b4100000002a207450100000001c15a2e01000000046345fbc100000001c14b880100000001c152db01000000000000000,0x7b4e066d32180000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,5,7,55],⟨[0,1],[]⟩⟩,[(670,.height 6),(14882,.height 7),(25314,.vote 1 2),(37167,.vote 4 5),(2961,.both 1 2),(6177,.both 3 4),(4579,.nested 4 5),(2289,.successor 5),(5961,.slope 6 7)],0x100000009dbd789510000000886d38ef10000000b75d7fc0100000008e5a4d33100000007c147a4f1000000058fee8fb100000007a745ae31000000058fead821000000060e5c4c71000000029904240100000008a805b991000000060e7a5e4100000004b080133100000002991dea2100000004147d1701000000011d9dad01000000064ca8023100000003b4a4ec2100000004f0cd457100000002392c020100000004f0eb5741000000023945c82100000003b4a4f501000000017b7c700100000003b492a581000000017b6dca01000000017b6deda1000000000000000,0x1e80334000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,5,7,63],⟨[0,1],[]⟩⟩,[(1452,.height 6),(13515,.height 7),(17014,.vote 1 2),(8984,.vote 3 4),(43738,.vote 4 5),(1782,.vote 5 6),(7483,.wait 1 2 1),(6032,.slope 6 7)],0x1000000092cc910010000000856aa9c010000000d264114210000000960f870010000000a2b02af4100000006aa6db4010000000a2af4094100000006aa66610100000004fe30cc010000000351fb370100000009cdd5ea21000000067fbdf80100000006d288df410000000351fb37010000000351fb370100000001a5c5a20100000005daa1e701000000042e73a50100000003585c84010000000282456301000000042e73a5010000000282456301000000028245630100000001ac2e420100000001ac3ce801000000000000000,0x1da700cd24800000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,7,71],⟨[0,1],[]⟩⟩,[(29446,.height 7),(3694,.vote 4 6),(4195,.both 1 2),(12780,.gap 3 6),(11035,.nested 4 5),(22184,.both 5 6),(16667,.successor 6)],0x100000016f3e21b71000000142a448de10000001589598ff1000000173114544100000010d4832d110000000e73c045010000000fd2d3f6810000000ffe6784610000000fb5e5334100000009857b14010000000fd2daef810000000ffe703ba10000000a1c5a50210000000a3965318100000009858589810000000448dc400100000014644ea0210000000d31a1fd410000000cda9f35810000000724168d410000000d31ac72c1000000076ca195a100000007241f448100000002db3862010000000d31b7f641000000076cab2de1000000072428dcc100000002db400f01000000076cb3e521000000031548e28100000002db470801000000000000000,0x10000,4⟩,
  ⟨⟨[0,0,1,1,7,5,7,79],⟨[0,1],[]⟩⟩,[(28896,.height 7),(15498,.vote 4 5),(2692,.vote 4 6),(13011,.nested 4 5),(27270,.both 5 6),(12633,.successor 6)],0x10000001ca4f350a1000000196a3ab0a10000001a4e0da5310000001868b14ba10000001b021b96410000001798efa831000000187cc29cc100000016976643310000000e8a5e94b10000000c1df946010000000ee771d6d10000000e8a6483710000000d151917810000000cb80bc42100000007452d65310000000573e25cc1000000169759a0d1000000122cfc10010000000c1df360a10000000916772a310000000c1dfc46c100000009167e94a10000000573dd4f0100000003a2938a010000000ae7cfb60100000003a29897c100000003a29e8681000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,5,7,87],⟨[0,1],[]⟩⟩,[(27468,.height 7),(3844,.vote 4 5),(6319,.vote 5 6),(3913,.both 1 2),(11921,.gap 3 6),(10293,.nested 4 5),(20694,.both 5 6),(15547,.successor 6)],0x1000000160e3502e1000000137485863100000014c3d08c7100000016472fda21000000105ffb5bc10000000e203c9b910000000f6f9530710000000f90566c710000000ea7c2ef1100000009537f20410000000e259784b10000000eeb4c80c100000008d1683c9100000008ec84491100000008e1c03b6100000003ff302ac1000000135d123d910000000caababf610000000bfda646a100000006a96288b10000000c3caa47c100000006df667e8100000006a9500f0100000002aa20060100000006a96288b100000002aa2ecdc100000002aa200601000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,0,1,1,7,5,7,95],⟨[0,1],[]⟩⟩,[(22154,.height 7),(25232,.vote 4 5),(24049,.vote 5 6),(6784,.wait 1 2 1),(352,.nested 4 5),(14645,.both 5 6),(6784,.successor 6)],0x10000001656e20551000000149f24c7510000001818b8cd2100000014abb2c171000000172dc5408100000012e769b4d10000001660fdbaa100000012f3f7aef10000000dbdcdbae10000000c0612a8610000000a65f6e83100000008bc69293100000008a984019100000006fe62c2a100000006deea1ea100000005272f0c21000000114cc306610000000dd7018d510000000b738b43310000000896a75ca100000006fe6d9c010000000540650a01000000052737ba01000000036f7a7c01000000036f71ce21000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,5,7,103],⟨[0,1],[]⟩⟩,[(32120,.height 7),(7943,.vote 4 5),(2570,.successor 2),(17345,.gap 3 6),(13876,.nested 4 5),(836,.successor 5),(11369,.both 5 6),(13939,.successor 6)],0x10000001a46dc8ab100000016f96de0b100000016f98015f1000000168b2692f10000001128b46e510000000f387394b10000000f387caf510000000eeeee1e510000000f81fc9a5100000007c0febf1100000015d35f65c10000001552a274910000000d7f569dc10000000cec455c110000000cec455c1100000005d0b62da10000001552c713910000000d91c83a410000000cec56731100000005d0c4d3a10000001172332b0100000009b138df0100000009b138df0100000003e07d260100000009b138df0100000003e07d260100000003e07d2601000000000000000,0x2000,4⟩,
  ⟨⟨[0,0,1,1,7,5,7,111],⟨[0,1],[]⟩⟩,[(31794,.height 7),(23526,.vote 4 5),(18908,.nested 4 5),(17613,.both 5 6),(8159,.successor 6)],0x10000001d2637f581000000199895bf810000001af12420a100000017c5b2a2a10000001ad82ae63100000016f46517f1000000184cf37911000000152181fb110000000d34f004610000000a90bf5cd1000000184d0560f1000000152190a18100000014c771e2c1000000119bfd23510000000a90c7806100000007ec953821000000152190a181000000127d5e59410000000a90c7806100000007ec953821000000119c04bc010000000d35038d0100000007ec9bbb01000000054867d201000000054867d201000000000000000,0x400,4⟩,
  ⟨⟨[0,0,1,1,7,5,7,119],⟨[0,1],[]⟩⟩,[(29841,.height 7),(12007,.vote 4 5),(2156,.successor 2),(15999,.gap 3 6),(13541,.nested 4 5),(12614,.both 5 6),(13843,.successor 6)],0x10000001869822ae100000015516f2be100000015517a4661000000151cc626010000000ff4435b310000000e2a8d1de10000000e2a92ab210000000e076eb2610000000e4dbdf6e10000000726d8216100000013e49473f100000013ed412ac10000000c4250b4710000000be17ea9910000000beb788561000000055d2071c100000013ed412ac10000000cb91327010000000beb788561000000055d2071c100000010556948c10000000925a5ab8100000008f09a9181000000039369b4010000000393785a01000000000000000,0x2000,4⟩,
  ⟨⟨[0,0,1,1,7,5,7,127],⟨[0,1],[]⟩⟩,[(24098,.height 7),(50398,.vote 4 5),(25504,.vote 5 6)],0x10000001aee7e3c01000000183d0b3601000000183d0b3601000000158b983001000000183d0b3601000000158b983001000000158b98300100000012da252a010000001028b224010000000d773f1e010000001028b224010000000d773f1e010000000d773f1e010000000ac5cc18010000000ac5cc180100000008145912010000001028b224010000000d773f1e010000000ac5cc180100000008145912010000000ac5cc1801000000081459120100000008145912010000000562e60c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,5,9,2],⟨[0,1],[]⟩⟩,[(8600,.height 7),(29251,.vote 1 2),(15243,.vote 4 5),(13562,.vote 5 6),(21178,.vote 6 7),(364,.successor 3),(1889,.nested 4 5),(3959,.both 5 6),(5955,.both 6 7)],0x100000008770a01c1000000077ee1fc51000000079182b2510000000687bc0b5100000008e43ee4e100000006e3485aa100000006f5e910a100000005ec1d7081000000044217b79100000003a66f2a8100000004805bbb2100000003d3725b6100000003ada0ad81000000030ab8ac61000000028390035100000001e7dd8401000000043415cc410000000362a21d81000000039d60f7e100000002d71f78e100000001855cbd51000000020816adc1000000018561907100000000b064a0e100000004ace08cf1000000040cead7f1000000036df7376100000003c98386b1000000032a8aed0100000001d8b7848100000001954147e100000001c24478c10000000151bd1a3100000000ca947121000000008714424100000001f0bc9ed100000001954e2641000000008718c36100000000871c9f81000000000000000,0x200384001134801808000000000001800448080000000000382011348200000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,0,1,1,7,5,9,3],⟨[0,1],[]⟩⟩,[(8750,.height 7),(29178,.vote 1 2),(15507,.vote 4 5),(13693,.vote 5 6),(20451,.vote 6 7),(372,.successor 3),(1928,.nested 4 5),(4041,.both 5 6),(6079,.both 6 7)],0x100000008818e7c21000000079ea4b05100000007b1a7009100000006a32a5271000000090a6a5321000000070075ea210000000713783a610000000604fcddc100000004530eed7100000003b4e41bc10000000492eadb4100000003e2df012100000003bc97d0c10000000316bf0631000000028cda447100000001eeb215c10000000447e9142100000003721fbf6100000003adabcda100000002e4227d81000000018b616841000000020ff701c1000000018b6128f100000000b266fe610000000422a1b87100000003805ad9c100000003dda67171000000033b60e44100000001e2a67321000000019daf20a100000001cbaa06010000000158bd8a4100000000ced8c8810000000089e4190100000001fb0819f1000000019db499410000000089e6eea10000000089e6bc01000000000000000,0x7080022d2006020000000000030008901000000000e08062690400000000000,7⟩,
  ⟨⟨[0,0,1,1,7,5,9,5],⟨[0,1],[]⟩⟩,[(7442,.height 5),(7829,.height 7),(36350,.vote 1 2),(15886,.vote 4 5),(11710,.vote 5 6),(13340,.vote 6 7),(147,.successor 3),(3308,.nested 4 5),(3988,.both 6 7)],0x10000000d741295410000000bc35f19410000000c037713c10000000a2a4e48810000000e48d033010000000ad6a382810000000b16bb7d01000000093d9927810000000677fcb201000000058b547c81000000073d331c8100000005da52ca8100000005da480641000000049ed7fee100000003b246658100000002c5ab1b810000000847352a6100000005c196d86100000005da42d6c1000000049ed3aca1000000024f61c32100000003149ceac1000000024f7412a100000000ec8e5e810000000764af3b410000000601cd9f4100000006ee3ad3c1000000058b5fad81000000033c0a674100000002c5a96101000000040140d1c10000000314a7af0100000003149ceac1000000024f7412a10000000162e2794100000000ec8e5e8100000003b248890100000002c5b4920100000000ec8ca4010000000162e8ef0100000000ec9b4a01000000000000000,0x600962030800000301080001c092210000040008002,6⟩,
  ⟨⟨[0,0,1,1,7,5,9,7],⟨[0,1],[]⟩⟩,[(4825,.height 5),(6160,.height 7),(32469,.vote 1 2),(17575,.vote 4 5),(14817,.vote 5 6),(19329,.vote 6 7),(95,.successor 3),(2144,.nested 4 5),(2586,.both 6 7)],0x10000000a0e1bf72100000008d68b392100000008f536c92100000007ae50c8410000000a982af601000000081e293bc1000000083cd4cbc100000006f5ee45c1000000050ac44a01000000045260bd4100000005794e35d100000004856c33410000000478b7e6810000000399e889f10000000300919bc100000002482d04c100000006088e0db10000000427f5d3b10000000446a163b1000000034c6f9dd100000001ccfcc651000000027a6801b100000001ccea76d100000000d761c24100000003e518de210000000398673cc10000000218ee222100000001cc3b768100000001ff46ec81000000017f74245100000000e61d3621000000009969804100000001cc2abc010000000099687601000000009959d001000000000000000,0x700089a400c10000000060089010000000e0062691030000020000,7⟩,
  ⟨⟨[0,0,1,1,7,5,9,9],⟨[0,1],[]⟩⟩,[(13906,.height 7),(27040,.vote 1 2),(26323,.vote 2 3),(4565,.vote 4 5),(4173,.vote 6 7),(3338,.both 1 2),(3656,.nested 4 5),(7663,.both 5 6),(9336,.nested 6 7)],0x10000000ab3b2ef11000000098c5d89310000000b96c97a6100000008d9bd1a210000000a12b996c100000007d9a74f210000000afaab2d61000000082c08617100000005b6c8a5d1000000051b853cf100000007dd5b4f7100000005b6c395410000000767627231000000051b81047100000003703a9a31000000031081746100000006dffae981000000051b8be91100000007676782c1000000051b853cf1000000028dc29e710000000456df4da1000000028dbe660100000001057f5c0100000006dfff21f1000000051b8f497100000007676c9351000000051b897561000000028dc6d6f10000000456e45e31000000028dc29e71000000010582bc6100000004e316ed510000000310882ad100000004e3104131000000031084d4c1000000010582bc610000000255496a4100000001057f5c01000000000000000,0x228c260000146244000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,0,1,1,7,5,9,11],⟨[0,1],[]⟩⟩,[(9442,.height 7),(30775,.vote 1 2),(34381,.vote 2 3),(2699,.vote 4 5),(10478,.vote 6 7),(2014,.nested 4 5),(4222,.both 5 6),(5989,.both 6 7)],0x10000000861eb49710000000753c80371000000076cbff6f10000000639038bc100000006f8530e910000000630a11091000000066b1d93d1000000055905dbb1000000042d119ff100000003951da651000000051656c5c1000000042cffac51000000044e7084b100000003950eb0a100000002c0df62a1000000024d97e92100000004b11abbb100000003d0389f9100000004190caf110000000332c6ca4100000001ca963a110000000268c074d100000001ca87446100000000dec52c21000000035a2536b100000002d0614831000000016830b801000000016821c25100000000900d90e10000000211c289a100000001b040428100000000901968c100000000900d7101000000000000000,0x108a21800010400006086886000000000000002,7⟩,
  ⟨⟨[0,0,1,1,7,5,9,13],⟨[0,1],[]⟩⟩,[(5510,.height 5),(7238,.height 7),(32675,.vote 1 2),(17195,.vote 4 5),(17955,.vote 5 6),(14127,.vote 6 7),(2449,.nested 4 5),(2851,.both 6 7)],0x10000000b91f8f8810000000a253fd4810000000a4848560100000008ca0af1410000000c778ec3c100000009921eece100000009c124fd410000000836ea09a100000005cd9027c10000000522742261000000063cea03c10000000540e2b77100000005223d9ce10000000447681ca100000003803fe5c100000002bd28c2a100000007138ffe4100000004dd40684100000004d91e491100000003d99ba5710000000223b5e69100000002bcee93a10000000223ba7a7100000001070440e1000000052191d951000000041ad90621000000020d675fc10000000247d3af1100000001b5dd7a7100000000af2040e100000002bca0f641000000020d78438100000000af26de010000000106bfcb4100000000af2a8781000000000000000,0x246121800000000912100000112291848c000000000000002,7⟩,
  ⟨⟨[0,0,1,1,7,5,9,15],⟨[0,1],[]⟩⟩,[(3854,.height 5),(7039,.height 7),(31476,.vote 1 2),(17916,.vote 4 5),(20487,.vote 5 6),(15520,.vote 6 7),(1713,.nested 4 5),(1995,.both 6 7)],0x10000000a85b43b81000000094e0d848100000009668eb6010000000822a766410000000b264f64c100000008ae9e06e100000008c71f3861000000078337e8a1000000059ad8c6c100000004eaa1696100000005edef993100000004ffe79bf100000004eb7b68610000000418dc8f61000000038d901ec100000002cc90e1a10000000629f6ab81000000042cd0df810000000445521101000000033eb08a31000000020c66335100000002d5cb2701000000020c6ac731000000012902a7e100000002df2d4921000000016f9971c1000000013255ebb1000000007a8b91e1000000016f8a9381000000007a824e01000000007a85f781000000000000000,0x24848600000000000221208000000001224a612180000000000000009000002,7⟩,
  ⟨⟨[0,0,1,1,7,5,9,23],⟨[0,1],[]⟩⟩,[(1080,.height 5),(1080,.height 6),(4620,.height 7),(19628,.vote 1 2),(6170,.vote 3 4),(27537,.vote 4 5),(21596,.vote 5 6),(18287,.vote 6 7)],0x1000000084ce1ba01000000078ae78601000000078ae7860100000006da611801000000079c5b4c01000000061866e401000000061866e40100000005566cb00100000004758c540100000003d278480100000003f9f3b4010000000375c5d0010000000356dfa80100000002d2b1c40100000002f197ec01000000024e83e001000000041044980100000002ca1c800100000002ca1c800100000002270874010000000183f468010000000210b79001000000018c89ac0100000001085bc80100000000d84b180100000000b964f001000000005cb27801000000003dcc5001000000003dcc5001000000000000000,0x34ff69041144d7f8a24e4830003422001000000c0000000002ff84880278001000000000001aff8b222899fd440100400006000003f200000000005f902000000000002,15⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,0,1,1,7,5,9,31],⟨[0,1],[]⟩⟩,[(1383,.height 6),(5907,.height 7),(22871,.vote 1 2),(24252,.vote 4 5),(26179,.vote 5 6),(18716,.vote 6 7),(691,.both 5 6)],0x100000008719f26c100000007a10d98c100000007a3f591a100000006d1f00731000000089104134100000006ecf8fe6100000006efe0f741000000061c677061000000052de4f25100000004757462a100000004dbda2f710000000432da0671000000042081a6e10000000377817de10000000389d9dd7100000002ce8154e10000000499f92fc100000003206ecbc1000000032356c4a100000002651d963100000001a6e467c100000002a400a40100000001fb007b010000000152005201000000007f736ca1000000002a80b0e1000000002a720ae1000000000000000,0x1f058e9228c00d000e0000800018000000007811a4091420400020000f82c7490d3160c00c000070048000000e00900000000002,9⟩,
  ⟨⟨[0,0,1,1,7,5,9,37],⟨[0,1],[]⟩⟩,[(10119,.height 6),(14167,.height 7),(34944,.vote 1 2),(24259,.vote 4 5),(4369,.both 1 2),(8095,.nested 4 5),(4048,.successor 5)],0x100000010e45418810000000eb3af9851000000143f1cc3410000000f74bea2c10000000f726566510000000c70ab2a8100000010add6dbd10000000c70b3822100000009cd22de01000000078a1ce30100000010adaae9d10000000c708ee3210000000e36e00e410000000a2d8a6ec1000000078a0bcc0100000005a788d9010000000b3a06942100000007eaa24ee10000000b3a0e016100000007eaa60581000000036493f50100000008c31e86d100000005a78445210000000243038a010000000b32db5641000000078a064dc100000008c31e86d100000005a78445210000000364854f010000000243038a010000000470dec4610000000242ffe081000000000000000,0x1e006b100000020000600000,7⟩,
  ⟨⟨[0,0,1,1,7,5,9,39],⟨[0,1],[]⟩⟩,[(9393,.height 6),(13151,.height 7),(36094,.vote 1 2),(26035,.vote 4 5),(4055,.both 1 2),(7515,.nested 4 5),(3757,.successor 5)],0x10000000fae3693010000000da5c405b100000012cb29ef410000000e58d116c10000000e56c06ae10000000b8c439d010000000f7b6d91310000000b8c2d4fa10000000919178f0100000006ff9c58010000000fab8f8bc10000000b8c384c210000000d6e1258710000000972c5eec100000006ffa88d01000000053fc03e810000000a6be01c61000000075942cba10000000a6bcc8e21000000075939048100000003263c7c01000000085268d6c1000000053fcdfa210000000219876c0100000006ffa30ec1000000053fbbaaa10000000326352901000000021978c601000000021983c281000000000000000,0x3c00988000000800006000000,7⟩,
  ⟨⟨[0,0,1,1,7,5,9,45],⟨[0,1],[]⟩⟩,[(8054,.height 6),(15857,.height 7),(34863,.vote 1 2),(16706,.vote 4 5),(4301,.both 1 2),(6354,.gap 1 3),(7970,.nested 4 5),(3985,.successor 5),(1909,.slope 6 7)],0x10000000e8034a9c10000000d0dfe2d5100000012029c81a10000000ced82dd0100000010fbc406310000000c3f7b0fc10000001213f24ed10000000c3f71f34100000007aadb36010000000711436301000000102ef0a1210000000af3a527810000000f5aebe381000000097ccee70100000005d72f55810000000508ad1f810000000c792a7ee100000007cb4c7ca10000000c791f8da100000007cb47040100000003572193010000000a48a3f7d100000005912ecd41000000023a1662010000000a48a3f7d100000005912ecd41000000023a16620100000005cadc67a1000000023a0f0f01000000000000000,0x3002a06000100000c0a8800000,6⟩,
  ⟨⟨[0,0,1,1,7,5,9,47],⟨[0,1],[]⟩⟩,[(4922,.height 6),(17739,.height 7),(31553,.vote 1 2),(25858,.vote 4 5),(4077,.both 1 2),(7554,.nested 4 5),(3777,.successor 5),(4520,.slope 6 7)],0x10000000fc2e041c10000000db7c1bf510000001280810fa10000000e5ba45b010000000e69bb23b10000000b9b7db1c10000000f901becd10000000b9b8d29c10000000806c9640100000005ea82d8010000000f522ad3410000000ad73270810000000c2baf40610000000806d28bc100000005ea82d80100000003ce3c4c010000000a79a65ee10000000762f596a10000000a79b7aba10000000762fe3d01000000032a69d201000000085d72f4610000000546b985c1000000021c468c010000000546b985c1000000021c468c01000000021c4ddf01000000000000000,0x3802a4600000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,9,55],⟨[0,1],[]⟩⟩,[(5041,.height 6),(12302,.height 7),(42019,.vote 1 2),(37007,.vote 4 5),(3631,.slope 6 7)],0x10000000d913982010000000ba10995010000000ba10995010000000a5648bb010000000b24fbc50100000009b0d9a80100000009b0d9a801000000083cbede0100000006b177760100000005b95bd60100000008a1a7630100000006b1777601000000077ce6518100000005b95bd60100000004c147890100000003c92be90100000007c0a2680100000005d079ce0100000005d079ce0100000004d865810100000002e83ce70100000003e051340100000002e83ce70100000001f0289a0100000002e852e00100000001f0374001000000000000000,0x1c00111000000000002000000003000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,0,1,1,7,5,9,63],⟨[0,1],[]⟩⟩,[(4021,.height 6),(13756,.height 7),(43317,.vote 1 2),(34038,.vote 4 5),(4868,.slope 6 7)],0x10000000de8247c010000000beb89d9010000000beb89d9010000000a9881db010000000b6c615b8100000009eeef360100000009eeef360100000008718463810000000736ad0601000000053a126301000000093347a9010000000736ad06010000000736ad0601000000053a126301000000053a126301000000033d77c00100000007f24d400100000005f5b9f00100000005f5b9f00100000004f770480100000002fadcf80100000003f926a00100000002fadcf80100000001fc93500100000001fca1f601000000000000000,0x600008000000000000000000c00000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,9,73],⟨[0,1],[]⟩⟩,[(27443,.height 7),(6312,.vote 4 5),(11358,.vote 4 6),(7929,.successor 3),(10572,.nested 4 5),(22158,.both 5 6),(14229,.successor 6)],0x1000000186fbdf6f100000016417128f1000000171223158100000012c7a71f5100000018ef36028100000014c754c2d1000000159806af61000000114d8d8ed10000000bd077f52100000009d865b3010000000ec4a167610000000bd07da0610000000d4a87d6e10000000a5666e58100000005e8361261000000046e2502c100000014e708c6a100000011563f95b10000001225fd9fd10000000e59852f210000000762525b7100000009d879b301000000076259718100000002f41c74010000000d1ed809e10000000a71022e910000000b41b41b210000000871465ef100000002f4256ec1000000046e40a70100000002f42b1a01000000000000000,0x24000,4⟩,
  ⟨⟨[0,0,1,1,7,5,9,75],⟨[0,1],[]⟩⟩,[(27329,.height 7),(6360,.vote 4 5),(11651,.vote 4 6),(7896,.successor 3),(10528,.nested 4 5),(22066,.both 5 6),(14170,.successor 6)],0x10000001858ed9891000000162cf20d9100000016fdd4fa8100000012b6da953100000018d88afd8100000014b47133b100000015855420a1000000113e5ad2b10000000bc3e687e100000009cdf173010000000eb4e6d3a10000000bc3e8b6a10000000d3c6711210000000a4b6a0b8100000005e1ec7ca1000000046970004100000015a4f5eca10000001146fd8d21000000129d0b38d10000000e4d7044e1000000075a788e110000000a4b796581000000075a7b488100000002f0f6ca010000000a6917fcf1000000086b7be99100000002f103414100000002f1057001000000000000000,0x24000,4⟩,
  ⟨⟨[0,0,1,1,7,5,9,77],⟨[0,1],[]⟩⟩,[(27688,.height 7),(2581,.vote 4 6),(14356,.both 1 2),(7999,.successor 3),(10666,.nested 4 5),(22355,.both 5 6),(14356,.successor 6)],0x100000012e44704110000001269e3395100000019df3a518100000011e140a9c10000001921b3aa4100000010ec9cbf810000001861f3d7b10000001063f22f810000000beb7d3b5100000009eef5440100000012583955710000000beb83337100000010daeadb310000000a6e2cb8c100000005f5c1f07100000004785b74e1000000166459cb610000000df191f061000000157abdbb810000000d68ef60d100000007732a1d910000000df3bc68c100000007733193c100000002fadcf8010000000df3be7111000000077333455100000002fade52e100000007ea2bf10100000002fae44b01000000000000000,0x1200,4⟩,
  ⟨⟨[0,0,1,1,7,5,9,79],⟨[0,1],[]⟩⟩,[(27339,.height 7),(11551,.vote 4 5),(6430,.vote 4 6),(7899,.successor 3),(10532,.nested 4 5),(22074,.both 5 6),(14175,.successor 6)],0x10000001939e75ed1000000170db88ed10000001828ea0e8100000013974d80f100000019e6088c81000000159503ff7100000016b0357f21000000121e9d0d710000000bc502726100000009ced57f010000000eb65205210000000bc50aaa210000000d3da191a10000000a4c5e528100000005e27bf4210000000469d7d4410000001659d84d11000000122ccd990100000013204d21410000000eb6628b21000000075b281dd10000000a4c79be81000000075b32638100000002f140080100000008d3db9a8100000002f146764100000002f14eae01000000000000000,0x820,4⟩,
  ⟨⟨[0,0,1,1,7,5,9,95],⟨[0,1],[]⟩⟩,[(22712,.height 7),(21971,.vote 4 5),(20339,.vote 5 6),(8501,.both 1 2),(4737,.successor 3),(13238,.both 5 6),(8501,.successor 6)],0x100000014f5629e4100000013f835505100000018464d5d6100000012c566ed1100000017e67c0ee10000001261a095b100000016afb895a1000000112ed23f910000000cb4a3a0a10000000b1e0f00410000000c3fb97da100000007f0e64b810000000a521d1b71000000065a51c331000000065a51d6e100000004c3bd50c10000001322beffc10000000de771e9a100000011ebfb79610000000cb4a3866100000007f0e63c31000000086480f22100000004c3bd6b01000000032d28f201000000032d28d7c1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,5,9,109],⟨[0,1],[]⟩⟩,[(36411,.height 7),(21977,.vote 4 5),(10403,.both 1 2),(20806,.nested 4 5),(10403,.successor 5)],0x10000001d26cf65f10000001a54975d610000002278044c610000001a28d335010000001ef2570971000000176c7f15610000001f8fec04610000001740baed010000000e887968010000000ba06120010000001f8fec04610000001740baed010000001c84c82801000000136096e3810000000ba061200100000008b848d8010000001c0a3ec171000000148466cd610000001ca7d3bc610000001458a2a50100000008b848d801000000164a1956310000000e8870404100000005d03090010000000b37420c6100000005d0293d01000000000000000,0x840000,4⟩,
  ⟨⟨[0,0,1,1,7,5,9,111],⟨[0,1],[]⟩⟩,[(35541,.height 7),(23842,.vote 4 5),(10154,.both 1 2),(20309,.nested 4 5),(10154,.successor 5)],0x10000001c747ed3e100000019b385170100000021a51792810000001988c3dd810000001e350037c100000016dd34cf810000001ecec74b0100000016b27396010000000e2f8dbc010000000b593d74810000001eceef938100000016b2948b810000001be40f954100000012ea1f21410000000b594fc4010000000882fbd3010000001b5eaff0410000001406e488010000001bf877038100000013dc234e810000000882ed2d01000000164bf101610000000e2f95f96100000005aca7e20100000005ac9ce581000000000000000,0x1080000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,0,1,1,7,5,9,127],⟨[0,1],[]⟩⟩,[(26743,.height 7),(73257,.vote 4 5)],0x10000001ae61c3d0100000017e8fca80100000017e8fca80100000014ebdd130100000017e8fca80100000014ebdd130100000014ebdd130100000011eebd7e010000000ef19de9010000000bf47e540100000011eebd7e010000000ef19de9010000000ef19de9010000000bf47e54010000000bf47e540100000008f75ebf0100000014ebdd130100000011eebd7e0100000011eebd7e010000000ef19de90100000008f75ebf010000000bf47e540100000008f75ebf0100000005fa3f2a01000000000000000,0x40000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,5,11,2],⟨[0,1],[]⟩⟩,[(8838,.height 7),(29328,.vote 1 2),(17595,.vote 4 5),(13364,.vote 5 6),(17640,.vote 6 7),(176,.successor 3),(2287,.nested 4 5),(4792,.both 5 6),(5980,.nested 6 7)],0x1000000093be14e41000000081949374100000007f89c66c100000007070e4d01000000096566bd410000000775c1f9410000000740edcdc100000006638581810000000478db458100000003d54f5f0100000004a17bbdc1000000040be7e3c100000003bd7b8ca10000000331d218e1000000028e3c768100000001eaad750100000003cdfda18100000003319f0c210000000198c8a8410000000198e4d1a100000000a3893c0100000005b86e844100000004e79b0b41000000042724bf010000000495d86b4100000003d5609181000000023c7af38100000001eab3ab0100000002214c2fc10000000198fb02e100000000f565608100000000a39afd01000000025939f5c100000001ea8f9a8100000000a37db10100000000a3943881000000000000000,0x2000001c301110100000000000400000000001800008000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,11,3],⟨[0,1],[]⟩⟩,[(8755,.height 7),(33111,.vote 1 2),(16741,.vote 4 5),(13189,.vote 5 6),(15093,.vote 6 7),(174,.successor 3),(2265,.nested 4 5),(4748,.both 5 6),(5924,.nested 6 7)],0x100000008d0d635c10000000805b441c100000007e55494c100000006f60e7841000000094ee3c0410000000763e18241000000072f89d9c10000000654348f01000000046e05934100000003cc1d568100000004961fd301000000040200a54100000003b45a6241000000032a0b1e410000000287fe11c100000001e607818100000003c50a30c1000000032a1d06a100000001950c39610000000194fee4e100000000a1fdba0100000004dbbf9fc1000000041d18b341000000048aebbd4100000003cc3da70100000002370d884100000001e6242881000000021c077741000000019510cd4100000000f303c0c100000000a20c0d810000000253c18e0100000001e6197e8100000000a20c0d8100000000a2016381000000000000000,0x30040e180884040000000000060000800000200600444410000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,11,5],⟨[0,1],[]⟩⟩,[(5703,.height 5),(6481,.height 7),(34550,.vote 1 2),(17103,.vote 4 5),(13424,.vote 5 6),(17035,.vote 6 7),(112,.successor 3),(2535,.nested 4 5),(3056,.both 6 7)],0x10000000ae6b51941000000098d53214100000009be70d9c100000008461765810000000b7d246d4100000008ca607d4100000008eea3efc10000000783203e810000000555647d01000000049264500100000005f612bd4100000004ced582c100000004e03e226100000003cf5d9121000000031a02d1010000000256f99e010000000499783e6100000003acdfa2a100000001e7a2470100000001e7b002a100000000d0d52c0100000005aa46fdc1000000049a581f810000000542e4a9c1000000043fcb8e81000000027a7a6301000000021fe4cc01000000031b28a341000000025c55fec1000000026dbe9e6100000001c548a321000000010fede30100000000b54f4601000000021fddbc8100000000b546400100000000b5513c81000000000000000,0xf4306260208000001c00204000001c8189882000004000,7⟩,
  ⟨⟨[0,0,1,1,7,5,11,7],⟨[0,1],[]⟩⟩,[(3354,.height 5),(5469,.height 7),(30063,.vote 1 2),(2903,.vote 3 4),(19237,.vote 4 5),(16513,.vote 5 6),(19107,.vote 6 7),(66,.successor 3),(1491,.nested 4 5),(1797,.both 6 7)],0x10000000919fd1a21000000081f72eb21000000083712b2b1000000075507a3f100000008cb4e722100000006d63a142100000006e3ff868100000005e659ff61000000046ef5178100000003ccd3e8a100000004e7e59061000000041bc5f7c100000003f31658b1000000032abdd69100000002c0153161000000021df2d861000000035a78a271000000029fe627c100000001955753210000000195650ec100000000d9abd2210000000381827261000000027faab6e100000001751bb811000000013fd0724100000001aa843451000000010a904941000000009fe7a411000000006a9b3421000000013fd91a81000000006a9a0a01000000006aa50681000000000000000,0x1e43804311808030000000000007000c440400000000001e040311a42030100040001000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,0,1,1,7,5,11,9],⟨[0,1],[]⟩⟩,[(10142,.height 7),(32621,.vote 1 2),(31673,.vote 2 3),(3032,.vote 4 5),(7525,.vote 6 7),(2656,.nested 4 5),(5567,.both 5 6),(6783,.nested 6 7)],0x1000000089076e531000000076e4cab3100000007b76a6801000000066ad69b610000000872a3b9a1000000070bc79511000000075baf0dd100000005f6018091000000042d7182d100000003bb846891000000052abc0d71000000042d6dad4100000004c23114a100000003bb813691000000028519ee71000000023e6e8ee1000000046ee407b100000003b8ac907100000001ddbb567100000001ddb8248100000000c0341a01000000059df2da81000000046b9f690100000004bb86e1c100000003b5f3618100000001db022791000000028194c6a100000001dafef59100000000be065ae100000002ba814f910000000239ef8cc100000000bdfb5e6100000000bdf8d001000000000000000,0x408a21800000010c10c2000000,7⟩,
  ⟨⟨[0,0,1,1,7,5,11,11],⟨[0,1],[]⟩⟩,[(7882,.height 7),(30936,.vote 1 2),(40969,.vote 2 3),(716,.vote 4 5),(11868,.vote 6 7),(1350,.nested 4 5),(2830,.both 5 6),(3448,.nested 6 7)],0x1000000074320fb3100000006619f7d31000000065a899dc10000000568616f3100000005b44d5f3100000004f168d49100000005874540c100000004b4c5504100000003f3ad6aa1000000036bc284e100000004bef885a100000003f3a25201000000040dede4d1000000036bb945b100000002cdf1fb61000000025c04fac100000002f12bf1d100000002a7509a2100000001b5e1427100000001b5d8034100000000fdb72c010000000233024b1100000001d154f9c100000000f17896e100000000f16f57b1000000006096a2c1000000015185b1d10000000110298db1000000006096a2c100000000608f3d01000000000000000,0x408a21c020002020000001d021a218080000000,7⟩,
  ⟨⟨[0,0,1,1,7,5,11,13],⟨[0,1],[]⟩⟩,[(3099,.height 5),(7135,.height 7),(31038,.vote 1 2),(18907,.vote 4 5),(17787,.vote 5 6),(19053,.vote 6 7),(1377,.nested 4 5),(1604,.both 6 7)],0x10000000a463820c100000009216c12c100000009351ecc4100000008067961810000000ac09cb2410000000877049641000000088ab74fc1000000075c11e50100000005a92e8c0100000004f1492281000000060629dea10000000502538981000000050dd7fac1000000041076de0100000003ae61560100000002e8fdff8100000003ef2c0e0100000003057ce40100000002084cb081000000020836b78100000001433b788100000002dc2bb181000000024f240301000000012796b9010000000152093a0100000000f645d9810000000062870e8100000001278ed7810000000062889c0100000000627d9f81000000000000000,0x30022440860000000000c010100000000030115204300000000800000001000000002,7⟩,
  ⟨⟨[0,0,1,1,7,5,11,15],⟨[0,1],[]⟩⟩,[(1890,.height 5),(6760,.height 7),(29692,.vote 1 2),(19254,.vote 4 5),(18897,.vote 5 6),(21690,.vote 6 7),(840,.nested 4 5),(978,.both 6 7)],0x1000000093a1ab8810000000842a03a81000000084ea46681000000075127d2810000000984be5cc10000000795c960c1000000079db0938100000006a450f8c100000005562eaa8100000004a11dde41000000054905868100000004699360810000000469936081000000038e3e33c100000003974a5e8100000002d9ff9fc1000000034ecd5ea1000000027b5e894100000001c71ff54100000001c71ff541000000014ef63d4100000001687803c100000000b43b26810000000096320191000000003c13254100000000b43e9401000000003c14dc01000000003c14dc01000000000000000,0x392c0308b110180080000000000060010100000000000c921022d222180000080008000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,0,1,1,7,5,11,23],⟨[0,1],[2]⟩⟩,[(28057,.vote 1 2),(20410,.vote 4 5),(20425,.vote 5 6),(11728,.vote 6 7),(4002,.both 1 2),(136,.successor 3),(3708,.both 5 6),(7552,.late 2 7),(3981,.late 2 8)],0x10000000a22c18fa10000000957995c410000000a7fe8ade100000008e5b56ec10000000a7073b2610000000873ece5c1000000098ca3f5e10000000802050781000000063a688f410000000556b046810000000536916cf100000004010166c10000000435fdd621000000031d413c81000000038f1bafc100000002ab5b8581000000038f225641000000038f1cccc10000000239741d610000000155b1250100000000e3cb6e01000000031d208e4100000002ab4dfc8100000001559f1cc100000000e3c4a98100000000e3c4a981000000000000000,0x18000080000000000000000000000004000000000000002,6⟩,
  ⟨⟨[0,0,1,1,7,5,11,23],⟨[0,1,2],[]⟩⟩,[(277,.height 5),(277,.height 6),(4168,.height 7),(22359,.vote 1 2),(6222,.vote 3 4),(24652,.vote 4 5),(23353,.vote 5 6),(18692,.vote 6 7)],0x1000000059e85b801000000059e85b80100000005176cc201000000059e85b801000000049053cc01000000049053cc0100000004093ad601000000037a35110100000002fb08ea0100000003626ea40100000002e3427d0100000002e3427d010000000264165601000000026c03250100000001ecd6fe01000000020c8a3a01000000018d5e1301000000010e31ec010000000165be080100000000ee7eb001000000003779a901000000002f8cda010000000017c66d01000000000fd99e01000000000fd99e01000000000000000,0x7fdfdfbeffdfff7fff7fffdffff7ffff3ffffffe3ffd520e3f97d26fdeeddf3ffffffc7e49c3ff8645fc03c07fe9067f8b2fe01ff0618617f00000003ddbffffff18000000000007feff7f7dff7ffbfff7fff7fffbfffe7ffffffe3ff4a463fcbf49bfbef777efe7ffffffc7f24c3fff0917fc001ff830841fdf7bb4fffffff8fc0000003fbef76bffffff8f800000000,45⟩,
  ⟨⟨[0,0,1,1,7,5,11,31],⟨[0,1],[2]⟩⟩,[(28460,.vote 1 2),(24879,.vote 4 5),(19486,.vote 5 6),(7022,.vote 6 7),(3823,.both 1 2),(4009,.both 5 6),(8018,.late 2 7),(4304,.late 2 8)],0x10000000ae4a0f07100000009f98270a10000000b0278ee81000000096c147c910000000b62139981000000093e4133810000000a365b5cc100000008a8651521000000069a261bf100000005c59a5fe10000000569f9f85100000004435b2b510000000470c86cf1000000035df31aa100000003c837bb5100000002e2cfaaa100000003f3ca43a100000003d90f1a910000000267aafd4100000001716a500100000000f646e00100000002e2c5bfe100000000f641eaa100000000f641eaa1000000000000000,0x4000100000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,5,11,31],⟨[0,1,2],[3]⟩⟩,[(33797,.vote 1 2),(22095,.vote 4 5),(18171,.vote 5 6),(6087,.vote 6 7),(4158,.both 1 2),(3852,.both 5 6),(7705,.late 3 7),(4135,.late 3 8)],0x1000000097be9c1c10000000ab1f65d41000000090db41ac10000000ada71b1c100000008c7f9c84100000009edd318410000000851aa7b810000000658034f41000000058bc664810000000558ee58b10000000418a028c100000004620a0581000000033c2ff28100000003a25283c100000002c5e24d8100000003b26b0fc100000003b2719fc1000000024f8674e10000000162e8ef0100000000ec9b4a0100000002c5f4868100000000ecabb98100000000ec9d1381000000000000000,0x40002000000000000000002,5⟩,
  ⟨⟨[0,0,1,1,7,5,11,31],⟨[0,1,2,3],[]⟩⟩,[(2979,.height 5),(2979,.height 6),(2979,.height 7),(59771,.vote 1 2),(12436,.vote 4 5),(14784,.vote 5 6),(4072,.vote 6 7)],0x100000007a8497f0100000006a898f40100000008fd34e30100000006fdd3cd0100000006fdd3cd0100000005fe23420100000004a937de0100000003fec22c0100000003a987530100000002ff11a10100000002ff11a10100000002549bef0100000002a9d6c80100000001ff61160100000003544c7a0100000002a9d6c80100000001aa263d0100000000ffb08b0100000000aa75b20100000001ff61160100000000aa75b20100000000aa75b201000000000000000,0x10000200000000,5⟩,
  ⟨⟨[0,0,1,1,7,5,11,37],⟨[0,1],[]⟩⟩,[(2672,.height 6),(18173,.height 7),(24554,.vote 1 2),(34415,.vote 4 5),(3750,.both 1 2),(6948,.nested 4 5),(3474,.successor 5),(6013,.slope 6 7)],0x10000000e0cde08e10000000c2ba940c10000000f02fd8ac10000000b332c95010000000d84ca38210000000aad76d8810000000e0a82b3c10000000a3ab1be0100000005603ce5010000000467c20e010000000af48cc86100000007512ee98100000009fc11f1610000000658b41281000000036f3fe4010000000276c50d0100000006cb8254c100000006cb80800100000002e9867e0100000004da78828100000001f1045401000000099f0a5481000000067888440100000007b1b4fec100000004da66330100000002e970850100000001f0f5ae0100000001f0f5ae01000000000000000,0x1e034c4180000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,0,1,1,7,5,11,39],⟨[0,1],[]⟩⟩,[(2655,.height 6),(16956,.height 7),(27837,.vote 1 2),(33701,.vote 4 5),(3528,.both 1 2),(6537,.nested 4 5),(3269,.successor 5),(5516,.slope 6 7)],0x10000000d4c259b410000000b876d6cc10000000e33bdc0410000000a9dabe0810000000cb7e9b7410000000a0ba4eec10000000d49f78f4100000009b3e5af810000000522f46b0100000004392e3a010000000a8c8147a100000006f676bae100000009a2bb16a1000000060cb089e1000000034f5963010000000265933201000000066487a7c100000006648c4c8100000002bd6139010000000490e388e100000001d38c62010000000616841a410000000490e388e100000002bd52930100000001d38c620100000001d3900b81000000000000000,0x3c0698830000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,5,11,45],⟨[0,1],[]⟩⟩,[(2241,.height 6),(18252,.height 7),(23747,.vote 1 2),(35529,.vote 4 5),(3686,.both 1 2),(6831,.nested 4 5),(3416,.successor 5),(6298,.slope 6 7)],0x10000000e40fd5cc10000000c67e380a10000000f7f2b28010000000bbfd9c4010000000d4a4e36610000000a7f4912c10000000d9693cf8100000009d7426b8100000006060c6781000000041d750f010000000c9c352fc100000008917062c100000009999b35a100000006060080a1000000041d6669010000000234d2ba0100000006ae14370100000006ae138a8100000002dce1300100000004c56ca1a100000001e88c5c01000000079082d42100000004c57ef12100000001e89b020100000001e8975881000000000000000,0x1e06b1180000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,5,11,47],⟨[0,1],[]⟩⟩,[(2218,.height 6),(17509,.height 7),(25735,.vote 1 2),(35125,.vote 4 5),(3549,.both 1 2),(6576,.nested 4 5),(3288,.successor 5),(6002,.slope 6 7)],0x10000000db86756410000000bf102a8d10000000ef38dc8210000000b580d80010000000ccb0307f10000000a1ab0ea410000000d1d3af3210000000981baab0100000005d50dae0100000003febad9010000000c2ea8c8c1000000084832ff01000000097098f2a100000005d518aa8100000003febad9010000000228680401000000066e0d6d21000000066e16ed0100000002c17143010000000497cf148100000001d64b82010000000497e1640100000001d65a280100000001d65a2801000000000000000,0x1e06588c000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,5,11,55],⟨[0,1],[]⟩⟩,[(3043,.height 6),(11222,.height 7),(43189,.vote 1 2),(35568,.vote 4 5),(2889,.vote 5 6),(4089,.slope 6 7)],0x10000000b4415320100000009abf5370100000009abf537010000000813d53c010000000a88ccdc0100000008dfe8e30100000008dfe8e3010000000747c8e80100000004e3954601000000041788f201000000067bb5410100000004e395460100000005afa8ed01000000041788f201000000034b754b01000000027f68f70100000004c875ea0100000003fc62430100000002643af50100000002643af5010000000198274e01000000026424fc01000000019818a801000000000000000,0x71010400000000000000000000180080000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,11,63],⟨[0,1],[]⟩⟩,[(1075,.height 6),(13770,.height 7),(40046,.vote 1 2),(38761,.vote 4 5),(6348,.slope 6 7)],0x10000000b6268de0100000009b9b0d70100000009b9b0d7010000000810f8d00100000009f43a31010000000810f8d0010000000810f8d001000000066840c90100000004bf88c2010000000316d0bb01000000066840c90100000004bf88c20100000004bf88c2010000000316d0bb010000000316d0bb01000000016e18b40100000004fa121c010000000425b9c201000000027d090e01000000027d090e0100000001a8b0b40100000001a8bf5a01000000000000000,0x3c4020c0000000000000000000010000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,5,11,75],⟨[0,1],[]⟩⟩,[(23105,.height 7),(22049,.vote 4 5),(13942,.vote 5 6),(5307,.successor 3),(8492,.nested 4 5),(17798,.both 5 6),(9306,.successor 6)],0x100000015be7b218100000013c146af8100000014859bb74100000010f6917f6100000012f86949610000001291a226c100000010f69e6cc10000000fc6ebd7c100000009d87d0fa100000008a8d52a410000000c37e74ee100000009d88977e1000000086214068100000008620dd2610000000519cdc9e100000003ea23a6c10000000f32ebe2e10000000cc097956100000006d22a2eb100000006d239b101000000031595ca0100000008b9209ba1000000071e16ad81000000025f58c1c1000000025f652a01000000000000000,0x48090000,5⟩,
  ⟨⟨[0,0,1,1,7,5,11,79],⟨[0,1],[]⟩⟩,[(21997,.height 7),(20289,.vote 4 5),(11745,.vote 5 6),(1973,.both 1 2),(6355,.successor 3),(8474,.nested 4 5),(17761,.both 5 6),(11405,.successor 6)],0x10000001475f7cbd100000012f30b2ce10000001498c12f81000000109271ae1100000012107a6c6100000011c41b6cc100000010928571c10000000f637ec121000000097835e77100000008493ca0e10000000c4f791571000000097836e0d100000007e43e31e100000007e444ce1100000004bc15b3d1000000038d1613a10000000e371f19a10000000bd67e47d100000005eb3a900100000005eb3bc7c1000000025e144001000000071a50c641000000025e1a99a1000000025e1b9301000000000000000,0x2409000,5⟩,
  ⟨⟨[0,0,1,1,7,5,11,95],⟨[0,1],[]⟩⟩,[(17649,.height 7),(31868,.vote 4 5),(23614,.vote 5 6),(6661,.both 1 2),(3575,.successor 3),(10236,.both 5 6),(6398,.successor 6)],0x10000001072a702110000000fac92642100000012d1e991a10000000ec40120c10000001083fdf4110000000e724314a10000000ffe74dca10000000d89af488100000009da81ff4100000008a02b15810000000901ee0101000000062de45101000000062f2e54c100000004f4c9cd6100000004f102ddc100000003b6a6e2810000000ad9ab232100000009e9939ac10000000636ae966100000003c5ae5b010000000283c992010000000274c21981000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,0,1,1,7,5,11,111],⟨[0,1],[]⟩⟩,[(28964,.height 7),(7594,.vote 1 2),(30339,.vote 4 5),(8276,.both 1 2),(16551,.nested 4 5),(8276,.successor 5)],0x100000017306c628100000014f1f02ac10000001b6b5f254100000014cf2e8b810000001960fb4a4100000012a2091141000000191b780bc1000000127f4772010000000b8f872901000000093fa00f81000000191b4fc341000000127f267c8100000016062601810000000f69fcbac1000000093f8dc00100000006efaa5001000000105221f7c1000000102f60588100000006efb8f6010000000b8f7eeba1000000049fc6e001000000049fd1dc81000000000000000,0x880000000,4⟩,
  ⟨⟨[0,0,1,1,7,5,11,127],⟨[0,1],[]⟩⟩,[(23783,.height 7),(76217,.vote 4 5)],0x100000017ebef0d0100000015437f280100000015437f2801000000129b0f430100000015437f2801000000129b0f4301000000129b0f43010000000ff29f5e010000000d4a2f79010000000aa1bf94010000000ff29f5e010000000d4a2f79010000000d4a2f79010000000aa1bf94010000000aa1bf940100000007f94faf010000000ff29f5e010000000d4a2f790100000007f94faf0100000007f94faf010000000550dfca01000000000000000,0x400000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,5,13,2],⟨[0,1],[]⟩⟩,[(4802,.height 5),(5928,.height 7),(33365,.vote 1 2),(14525,.vote 4 5),(12056,.vote 5 6),(24523,.vote 6 7),(95,.successor 3),(2134,.nested 4 5),(2573,.both 6 7)],0x100000009d260ce41000000089cb29db100000008b0674f910000000770d84ba10000000a4088bd6100000007dffe9b6100000007fe858c6100000006befd02e100000004dc15c581000000042a4771a1000000054ccc47e1000000045d3113a1000000045083e24100000003788d1cf100000002dff5f461000000022e349561000000042d2d27910000000339f327a100000001bc533b6100000002632f0f9100000001bc4a13a100000000cacbc121000000057700281100000004a6b7d81100000003e0436691000000044f69b6510000000393cdfe6100000002164ca19100000001c9e42e4100000001fccdd041000000017d8fba2100000000e4f8919100000000989d132100000001c9f6c5010000000098aa08010000000098a2b501000000000000000,0x1c18980800000000300808000000000701898080000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,5,13,3],⟨[0,1],[]⟩⟩,[(4963,.height 5),(6149,.height 7),(33562,.vote 1 2),(14955,.vote 4 5),(12299,.vote 5 6),(23110,.vote 6 7),(98,.successor 3),(2206,.nested 4 5),(2660,.both 6 7)],0x10000000a226be00100000008ece6e34100000009014595c100000007b65dbe810000000a9f88fa0100000008294f16010000000848ddb30100000006fdf97281000000050a2e3b010000000451d11c81000000057ebcb1e100000004867924010000000479637b81000000039989a2a100000002fbc7c881000000024371d781000000045328ba2100000003572914e100000001ccbb92210000000279e3802100000001ccc4b9e100000000d2d4508100000004cec150c10000000401a25441000000047493abc100000003b2a83081000000022847214100000001d9542b01000000020dfc3281000000018a76d96100000000ecb4ff41000000009dc9368100000001d94c8d01000000009dc1be01000000009dc91101000000000000000,0x718980800000000601010000000e062602000000000,7⟩,
  ⟨⟨[0,0,1,1,7,5,13,5],⟨[0,1],[]⟩⟩,[(17956,.height 7),(17617,.vote 1 2),(9815,.vote 4 5),(4732,.vote 5 6),(10842,.vote 6 7),(12149,.both 1 2),(358,.successor 3),(4646,.nested 4 5),(9737,.both 5 6),(12149,.nested 6 7)],0x10000000ce0e652610000000c5e8cd3710000001373c811410000000df0f1d4910000000f1fd8c1910000000acab0dd5100000011c030f7810000000bf85cca1100000008bfcdc77100000007487129710000000df2b7507100000008387dd3010000000b9f1fec81000000067d6d1061000000053120fa9100000003e4d540210000000b9f132b31000000067d626f51000000033eaca3c100000007ba4b4351000000033ebbd8c1000000014c477a010000000d4c8b2281000000086fd8a2d10000000ca6570aa100000007c9a6f6a1000000048afc0fb100000003e4cf3ae100000008c19968710000000453a7650100000007ba497e81000000033eba5f6100000001f26e4991000000014c464c21000000081b61003100000003e4d41241000000014c42a2a100000004dcba69a1000000014c4ecd01000000000000000,0x3128402003130840402,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,0,1,1,7,5,13,7],⟨[0,1],[]⟩⟩,[(5566,.height 5),(6709,.height 7),(35285,.vote 1 2),(16200,.vote 4 5),(12143,.vote 5 6),(18531,.vote 6 7),(110,.successor 3),(2474,.nested 4 5),(2983,.both 6 7)],0x10000000b1c8200b100000009c076e1b100000009e3daf0b10000000876184ce10000000ba282d2c100000008ea6c94c1000000091a5c512100000007ac9f2aa100000005817baa8100000004b80d82e1000000060438e5a100000004f31e59e100000004e46fcdc100000003eebd8d61000000033dd35321000000027470262100000004c6f6504100000003b1b17b7100000001f757e7b100000002b42f684100000001f7610f7100000000e1bfc161000000047e3966b10000000425a02521000000026b5c85b10000000212ce3ec1000000024ddf15c100000001ba5e29f1000000010973efb100000000b0f0a3610000000212ce3b0100000000b0ecf80100000000b0f44b01000000000000000,0xc22c20600000060102000000e18b0100000800,6⟩,
  ⟨⟨[0,0,1,1,7,5,13,9],⟨[0,1],[]⟩⟩,[(13905,.height 7),(34205,.vote 1 2),(12549,.vote 4 5),(8157,.vote 5 6),(10530,.vote 6 7),(3656,.nested 4 5),(7663,.both 5 6),(9335,.nested 6 7)],0x10000000c3c61b0010000000aae8e6d010000000b03158b61000000094afeb9310000000f6e3b3bc10000000bcd0aeb410000000c41cc7c010000000a36d38b6100000005dad114d10000000620e1aa21000000071023287100000005b6a649410000000678103551000000051b6a2111000000037022cc7100000003106f24e1000000067830bd21000000051b853cf1000000028dc29e710000000367a88801000000028dbe660100000001057f5c0100000009cffec1c100000007344dcd4100000007a90f5e010000000620d61b6100000003106396210000000367922151000000028dabbb110000000105706ce1000000041605e0f1000000031084d4c1000000010582bc6100000001883f0a0100000001057f5c01000000000000000,0x93103000100400c2982000,6⟩,
  ⟨⟨[0,0,1,1,7,5,13,11],⟨[0,1],[]⟩⟩,[(3874,.height 5),(2152,.height 6),(5196,.height 7),(32166,.vote 1 2),(18747,.vote 4 5),(16230,.vote 5 6),(19912,.vote 6 7),(1722,.nested 4 5)],0x10000000ad02b1f81000000098f1abd8100000009a7bce481000000085a5b6f010000000b3f01258100000008bce0618100000008d5828881000000078821130100000005bf98840100000004ed5e2801000000060f484bc1000000051674f48100000004ff788e41000000041b2cf3c100000003a0005c0100000002cdc600010000000451436341000000034173a5c1000000020d91e60100000002dfd91341000000020d9b0dc100000001295148010000000382f29d8100000002e2dbf30100000001716a50010000000133e1bfc1000000007b237001000000017171a301000000007b237001000000007b2ac301000000000000000,0x8454810c000000000204040000001822a40300000000000,7⟩,
  ⟨⟨[0,0,1,1,7,5,13,13],⟨[0,1],[]⟩⟩,[(13409,.height 7),(34731,.vote 1 2),(13914,.vote 4 5),(8113,.vote 5 6),(9916,.vote 6 7),(3525,.nested 4 5),(7389,.both 5 6),(9002,.nested 6 7)],0x10000000bccba83810000000a4d1810810000000a9e98712100000008f635cdd10000000ddfd4aac10000000ae08fc4c10000000bd1e9e58100000009d99a622100000005a570873100000005e8fb5b6100000006cfb0565100000005827b0c01000000063cef6d6100000004ecc51b810000000350cbee1100000002f47d0221000000063d046b2100000004eccff03100000002766ed5e100000003487d67c100000002765f6d6100000000fc2baa01000000076325688100000005e8ebba2100000002f4785d610000000348746df1000000027657f28100000000fc25ae2100000003f0a1871100000002f47aafc100000000fc2d0121000000017a31044100000000fc20ad81000000000000000,0x12620600108200c4c440002002,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group47 : List Query := [
  ⟨⟨[0,0,1,1,7,5,13,15],⟨[0,1],[]⟩⟩,[(4364,.height 5),(2425,.height 6),(5136,.height 7),(33746,.vote 1 2),(18820,.vote 4 5),(15906,.vote 5 6),(17664,.vote 6 7),(1940,.nested 4 5)],0x10000000b4cc7c20100000009f79a73010000000a135af10100000008b04d63010000000bc9a2a601000000091f480801000000093b08860100000007d7faf80100000005ea3247010000000511dfdc01000000064e3b688100000005402f5401000000053087c28100000004399c170100000003aed9a10100000002d687360100000004953be68100000003778f9381000000021cbbbc0100000002f5207681000000021cce0b810000000125e26001000000034071780100000001a038bc01000000015ae62701000000008ac2760100000001a02a1601000000008ab3d001000000008ac27601000000000000000,0x8454810c0000002040800000c11520180000000,7⟩,
  ⟨⟨[0,0,1,1,7,5,13,23],⟨[0,1],[]⟩⟩,[(931,.height 5),(931,.height 6),(4787,.height 7),(19448,.vote 1 2),(6226,.vote 3 4),(28282,.vote 4 5),(20980,.vote 5 6),(18413,.vote 6 7)],0x1000000083ed5890100000007809ace0100000007809ace0100000006ce7a3801000000078cb4f30100000006103f7d0100000006103f7d01000000055204c2010000000479272e0100000003d58f4c01000000040e9bca010000000385a6c101000000036b03e80100000002e20edf0100000002fcb1b801000000025919d60100000002c3a53a0100000002200d5801000000017c7576010000000223d42401000000019adf1b010000000111ea120100000000ba73ef01000000009fd11601000000004fe88b01000000003545b201000000003545b201000000000000000,0x769ff748d10d3fc6893e401a0000c100800001e0000000006bff148813f8000800002000000001d9ff8d22886bff108028010003e000005ff080000000002ff8410000000000002,17⟩,
  ⟨⟨[0,0,1,1,7,5,13,31],⟨[0,1],[]⟩⟩,[(249,.height 5),(249,.height 6),(6562,.height 7),(22300,.vote 1 2),(25630,.vote 4 5),(22145,.vote 5 6),(22864,.vote 6 7)],0x1000000087c00b70100000007b203bb0100000007b203bb0100000006e806bf01000000088320720100000006ef267a0100000006ef267a010000000625297e0100000005540cc70100000004912f860100000005378ddb01000000047bd055010000000474b09a0100000003b8f3140100000003c012cf0100000002fd358e010000000319b47a010000000256d739010000000193f9f80100000002eef61801000000023338920100000001777b0c01000000002abe6201000000000e3f7601000000000e3f7601000000000000000,0x3ffd47a3fc41e2006f007f0007000f000000007fe9187f8005e0f01e0000f00003ffd23fe0bfe20f000df00fe001f800003fd2000000001ff48002104010002,16⟩,
  ⟨⟨[0,0,1,1,7,5,13,37],⟨[0,1],[]⟩⟩,[(12374,.height 6),(17324,.height 7),(19589,.vote 1 2),(18541,.vote 4 5),(17324,.wait 1 2 1),(9899,.nested 4 5),(4950,.successor 5)],0x100000011fa6706e100000010986124e10000001caad10dc100000012e676d9c100000014d4a641e10000000dd45560e100000017d770edc10000000f3660c1210000000bfc4684010000000938384f0100000017d744fbc10000000f363c22210000001551ec38c10000000c722f73c1000000093827380100000006ea1d6a0100000010ae992fc100000009ae42d0810000000426204c010000000e291bcdc100000006ea18d62100000002c40bc40100000010ae7490c1000000093821b9c10000000e291bcdc100000006ea18d621000000042611a60100000002c40bc40100000008625144c100000002c4081a81000000000000000,0x31490000008000,5⟩,
  ⟨⟨[0,0,1,1,7,5,13,39],⟨[0,1],[]⟩⟩,[(11406,.height 6),(15969,.height 7),(20229,.vote 1 2),(22738,.vote 4 5),(15969,.wait 1 2 1),(9125,.nested 4 5),(4563,.successor 5)],0x10000001092648d210000000f4c1083210000001a6cc7b301000000116c034e4100000013338730e10000000cbf686f2100000015fa0efc210000000e05c5a0e10000000b0c413401000000087f96af0100000015c015a2610000000e05a101e1000000135ec886910000000b78f9d841000000087f859801000000065fa432010000000f6095250100000008ec6d3b8100000003d30ac4010000000cd3c95c61000000065fa8c5e1000000028ca81401000000087f8b1641000000065fa8c5e100000003d2fc1e01000000028ca81401000000028cabbd81000000000000000,0xca4400000020000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated47 : group47.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group48 : List Query := [
  ⟨⟨[0,0,1,1,7,5,13,45],⟨[0,1],[]⟩⟩,[(12191,.height 6),(17068,.height 7),(19710,.vote 1 2),(19334,.vote 4 5),(17068,.wait 1 2 1),(9753,.nested 4 5),(4876,.successor 5)],0x100000011b6463b2100000010597cae210000001c4582ec41000000129ecf58410000001485bc0b210000000d9fe99421000000177d1a7d410000000efcb4f5e10000000bfd613b01000000091549700100000019f90d46c1000000100264d7c10000001501624bc10000000c43316c4100000009899c7d8100000006d0021081000000106f62234100000009898dd781000000041663fa010000000df3a6484100000006d006a46100000002b9a1c0010000000df3904f4100000006cff454e100000002b9931a010000000842a1824100000002b996c381000000000000000,0x32a40000008000,5⟩,
  ⟨⟨[0,0,1,1,7,5,13,47],⟨[0,1],[]⟩⟩,[(11428,.height 6),(15999,.height 7),(20216,.vote 1 2),(22647,.vote 4 5),(15999,.wait 1 2 1),(9142,.nested 4 5),(4571,.successor 5)],0x1000000109a6ca4810000000f537778810000001a805acc810000001174610781000000133ccfec010000000cc58e39c1000000160499d5210000000e0c7fbc410000000b3d3a50010000000883b7d00100000017f8d14fb10000000f01b3f3c1000000136833ef510000000b7e938f8100000008f0b434010000000662c9dc010000000f67eae9c100000008f0ace10100000003d4df84010000000cd9febd010000000662c0b441000000028dea58010000000662c0b441000000028dea5801000000028de30501000000000000000,0x654400000020000,5⟩,
  ⟨⟨[0,0,1,1,7,5,13,55],⟨[0,1],[]⟩⟩,[(10479,.height 6),(10822,.height 7),(29652,.vote 1 2),(38225,.vote 4 5),(10651,.both 1 2),(171,.slope 6 7)],0x10000000d742515510000000c59d7e84100000012168414810000000cb25285010000000f675269a10000000a4ae107e10000000ee27b40310000000a1e1cd9010000000a449e068100000007e746fc010000000f8d9754e10000000a449e06810000000cabd16cd100000007e746fc0100000007df1ab30100000005e755db0100000009b29d89e100000005f3a3450100000003922ec30100000007512907e100000003922ec3010000000261748201000000039218ca01000000026165dc01000000000000000,0x18908000000000000c000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,13,63],⟨[0,1],[]⟩⟩,[(8195,.height 6),(13343,.height 7),(30805,.vote 1 2),(34314,.vote 4 5),(10769,.both 1 2),(2574,.slope 6 7)],0x10000000d9a76b7f10000000c7d017bc10000001249f114810000000cd67020010000000f932b0e610000000a682be7210000000f0cc89f910000000a3ae159810000000a0406a001000000078b492e010000000f86b6d9d10000000a0406a0010000000c79fc9251000000078b492e0100000007b49e3c01000000054c69360100000009ce1ea5a10000000604848f01000000039c4f89010000000765e99fa1000000039c4f890100000002683506010000000268350601000000000000000,0x200000000000400000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,13,77],⟨[0,1],[]⟩⟩,[(30508,.height 7),(14704,.vote 1 2),(2242,.vote 4 5),(1819,.vote 4 6),(18600,.both 1 2),(1367,.successor 3),(9527,.nested 4 5),(19967,.both 5 6),(1267,.successor 6)],0x10000001296a88351000000119030dcd10000001b29fdc981000000124871be4100000016bf05bc610000000f9f1bdc6100000019d562077100000010f3d1c7010000000c956b08910000000b40c6dc2100000013b56a27f10000000c957c40b10000001260ca30b10000000b40d814410000000742ae143100000005ee017d610000001be01234e10000001226a6d4110000000b7f2ce6f100000013e4001fc10000000b7f426d2100000006892ef6010000000e948c85510000000707b1461100000002a95b5c610000000874a9afc100000002a96c9481000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,5,13,79],⟨[0,1],[]⟩⟩,[(23672,.height 7),(15358,.vote 4 5),(7760,.vote 5 6),(5865,.both 1 2),(6839,.successor 3),(9119,.nested 4 5),(19113,.both 5 6),(12273,.successor 6)],0x100000014cb97b7d1000000139e20fe21000000171028254100000011d58cb811000000133ddee4a10000000f4958856100000015ca062721000000108f6c26a10000000a30dd42f100000008eabf8ae10000000e255887b10000000a30dc72d10000000cdf3962f1000000087e15e3d100000005186bae5100000003d250cfa100000011f7debee10000000cbd3bfeb1000000065ea049410000000a5322ad01000000065e9f4521000000028c418a0100000007a4bb41c1000000028c3eb0a1000000028c3de081000000000000000,0x9080,4⟩,
  ⟨⟨[0,0,1,1,7,5,13,95],⟨[0,1],[]⟩⟩,[(19321,.height 7),(43157,.vote 1 2),(2289,.vote 4 5),(9253,.vote 5 6),(3456,.both 1 2),(4030,.successor 3),(11262,.both 5 6),(7232,.successor 6)],0x10000001005d534e10000000eba7f8be10000000ffd7f5d710000000ced5273410000000f1b71efb10000000b936acdb10000000ea39978010000000b936e55710000000acefd272100000009751955410000000936412aa100000006c156078100000007b8fea82100000005677578f10000000567782461000000040d97e1c10000000c768dc111000000094358f92100000006c1664371000000063bc3dc01000000040d9b710100000002b3bcf60100000002b3c80cc1000000000000000,0x200,5⟩,
  ⟨⟨[0,0,1,1,7,5,13,109],⟨[0,1],[]⟩⟩,[(37943,.height 7),(18693,.vote 4 5),(10841,.wait 1 2 1),(21682,.nested 4 5),(10841,.successor 5)],0x10000001e49f56d810000001b4290738100000023f7e53a410000001b42941d0100000020166924f1000000183b2b798100000020f0804041000000183b2f23010000000f24f8e2010000000c1d93e80100000020f0804041000000183b2f23010000001dc8d4ff81000000143156d4810000000c1d93e80100000009162eee010000001de91b46410000001533ca290100000009162eee010000001748f2afe10000000f250209c1000000060ec9f4010000000bbcbd6a41000000060ed14701000000000000000,0x21000,4⟩,
  ⟨⟨[0,0,1,1,7,5,13,111],⟨[0,1],[]⟩⟩,[(37057,.height 7),(20592,.vote 4 5),(10588,.wait 1 2 1),(21176,.nested 4 5),(10588,.successor 5)],0x10000001d94dec9010000001a9f960a010000002320e3ff010000001a9f9d5d010000001f5697584100000017aa4d4b01000000202b9b400100000017aa549e010000000eca6bbb010000000bd522fc01000000202b9b400100000017aa549e010000001d236f81c100000013b8a59d010000000bd522fc0100000008dfda3d010000001d3652810100000014b50bdf0100000008dfda3d01000000174bc4ac810000000eca7e0a8100000005ea917e0100000005eaa02401000000000000000,0x42000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated48 : group48.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group49 : List Query := [
  ⟨⟨[0,0,1,1,7,5,13,127],⟨[0,1],[]⟩⟩,[(27402,.height 7),(27300,.vote 1 2),(45299,.vote 4 5)],0x10000001b8fcc2e01000000187fd1f001000000187fd1f001000000156fd7b2010000001b8fcc2e01000000156fd7b201000000156fd7b201000000125fdd74010000000f4fe336010000000c3fe8f801000000125fdd74010000000f4fe336010000000f4fe336010000000c3fe8f8010000000c3fe8f801000000092feeba01000000125fdd74010000000f4fe33601000000092feeba010000000c3fe8f801000000092feeba01000000061ff47c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,5,15,2],⟨[0,1],[]⟩⟩,[(9912,.height 7),(28228,.vote 1 2),(18994,.vote 4 5),(10751,.vote 5 6),(17272,.vote 6 7),(198,.successor 3),(2564,.nested 4 5),(5375,.both 5 6),(6706,.nested 6 7)],0x10000000a5b378c4100000009155508c100000008f0afa02100000007e1c27a710000000a72f87b010000000847218f0100000008227c2661000000072a30eae100000005040bf911000000044c88252100000005315fbb910000000489ab15c10000000431a32681000000039511d23100000002ddb9b5b10000000226439d6100000003952e6e7100000001caa05ef100000001ca8cea8100000000b772e401000000066a3fa64100000005801694c100000004a83d7871000000050d9c8d01000000044c655ae10000000281f9db1100000002262f792100000002635269c100000001ca72983100000001131a7bb100000000b75dd56100000002264bdac100000000b773ce6100000000b7643e01000000000000000,0x40000038311820600000010000000003000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,15,3],⟨[0,1],[]⟩⟩,[(9965,.height 7),(36962,.vote 1 2),(13267,.vote 4 5),(8491,.vote 5 6),(16392,.vote 6 7),(199,.successor 3),(2578,.nested 4 5),(5404,.both 5 6),(6743,.nested 6 7)],0x10000000a08e621410000000921b89c8100000008fcde328100000007ec800b810000000a81417a41000000085270d641000000082d966c410000000733f87201000000050ad8888100000004525cbd8100000005386e2281000000048fd620c10000000437535e410000000399ecc4c100000002e1959c81000000022925a001000000039a07358100000001ccff06e100000001ccf251c100000000b85d44010000000587e6488100000004aedc59810000000514cd244100000004528362010000000285921a81000000022944f1810000000266be54c100000001cd039ac10000000114ac728100000000b86b18010000000229421a0100000000b86ec18100000000b8649701000000000000000,0x1c65810000000c00000000e19604000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,15,5],⟨[0,1],[]⟩⟩,[(15111,.height 7),(21900,.vote 1 2),(10873,.vote 4 5),(7256,.vote 5 6),(12007,.vote 6 7),(10224,.both 1 2),(301,.successor 3),(3910,.nested 4 5),(8194,.both 5 6),(10224,.nested 6 7)],0x10000000b96405a010000000b288b5f0100000010a73d07410000000c03f391210000000d93ec978100000009ee7daf810000000f6d2f57c10000000aec5a234100000007a56b70e1000000068dce37c10000000b8bef106100000006eb154e01000000096b45a4b100000005763c77d1000000045e8d8da10000000346ec894100000005761c96e100000002bb09b79100000002bb2070c10000000117a2ea010000000b310e754100000007199674210000000a82d23ac1000000068dce7b4100000003d2b13de10000000346e579c1000000075e6f652100000003a42c900100000006245ce6b100000002bb252ed100000001a37644a10000000117a6b5410000000346da5b810000000117980f410000000117aa3d01000000000000000,0x3821001800c1080000,5⟩,
  ⟨⟨[0,0,1,1,7,5,15,7],⟨[0,1],[]⟩⟩,[(10583,.height 7),(37207,.vote 1 2),(15034,.vote 4 5),(8997,.vote 5 6),(12332,.vote 6 7),(211,.successor 3),(2738,.nested 4 5),(5739,.both 5 6),(7160,.nested 6 7)],0x10000000a74f77641000000094c38aa41000000098b867921000000086a444db10000000ac1b4f7010000000870375f0100000008af852de100000007a6674e61000000055ae68ed100000004970c3fa1000000058b6686d100000004d853d7c1000000047a65992100000003d3352e91000000030f5f16f1000000024b8777e100000003d34421f100000001e9a6a4d100000001e9a0d94100000000c3dd9a0100000004f8df18b10000000496f0e66100000002ad5ef3d1000000024b7371a1000000028cbb09c100000001e98b2d910000000125b515f100000000c3cc43e1000000024b8c1ac100000000c3dae9e100000000c3d64701000000000000000,0x1c658100000180000001c65810000400,6⟩,
  ⟨⟨[0,0,1,1,7,5,15,9],⟨[0,1],[]⟩⟩,[(10450,.height 7),(32696,.vote 1 2),(16683,.vote 4 5),(11979,.vote 5 6),(13461,.vote 6 7),(2607,.nested 4 5),(5465,.both 5 6),(6658,.nested 6 7)],0x10000000961c539010000000836cb230100000008731234210000000729f495910000000ba911454100000008f3dec641000000093025d76100000007c2e708a10000000497b9587100000004ba7185e10000000581d38431000000046e9c1b810000000500a2389100000003f0a6012100000002bff5b3d1000000026c739ba100000003ca9c0b3100000001f860124100000001f84f16a100000000d8fae00100000006ffad7541000000052375d641000000055fbce761000000045efb88a1000000022f80e5e10000000275b1989100000001d232d12100000000ba7ddba1000000022f81f5c100000000ba852ea100000000ba779881000000000000000,0x309440600000010204000182548430000000,7⟩,
  ⟨⟨[0,0,1,1,7,5,15,11],⟨[0,1],[]⟩⟩,[(8247,.height 7),(30051,.vote 1 2),(17637,.vote 4 5),(15283,.vote 5 6),(21059,.vote 6 7),(1367,.nested 4 5),(2865,.both 5 6),(3491,.nested 6 7)],0x1000000085265e8c100000007667313c100000007860dcfe1000000068a4d9cd10000000952485481000000077a62aa8100000007680cfa21000000068b4b4e210000000492cd36b10000000455cdd9e100000005039922f1000000042e1493810000000448b47771000000039cd4ca4100000002fd135511000000028216ea2100000002c2cf15b100000001ce61f30100000001ce651ba1000000011023f80100000002b1c0ce81000000024abb6e21000000012561f1e100000000f47ade410000000061cefa2100000001254e7fc10000000061c3fda10000000061c68481000000000000000,0x3022c4818000000000180202000000000303169221800008000800000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated49 : group49.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group50 : List Query := [
  ⟨⟨[0,0,1,1,7,5,15,13],⟨[0,1],[]⟩⟩,[(10477,.height 7),(32415,.vote 1 2),(17626,.vote 4 5),(13494,.vote 5 6),(12779,.vote 6 7),(2338,.nested 4 5),(4900,.both 5 6),(5970,.nested 6 7)],0x100000009c5ecad01000000089a2cd60100000008d03a7b81000000078973d1c10000000b2622340100000008cea28601000000095a16f68100000007f2eab88100000004fbe67e4100000004fb5af78100000005cde829c100000004b7703f81000000053a60f0610000000426cf29a100000003159339c100000002ab05458100000003b56a898100000002135fcca100000002136635410000000101e4820100000004d192ad8100000003eb58b08100000001f5ad71810000000234b36a6100000001a213e4a100000000a73c418100000001f5a3ec0100000000a734ee8100000000a73a0f01000000000000000,0xc25108600000400100000c12a44860000000,7⟩,
  ⟨⟨[0,0,1,1,7,5,15,15],⟨[0,1],[]⟩⟩,[(8952,.height 7),(30934,.vote 1 2),(18194,.vote 4 5),(15721,.vote 5 6),(17921,.vote 6 7),(1465,.nested 4 5),(3071,.both 5 6),(3741,.nested 6 7)],0x1000000090ee5fe41000000080ec796410000000830a70021000000071f98e33100000009eb9f6b0100000007eb629b01000000080d4204e1000000071d6b17e100000004fd7ca95100000004b8e07e21000000057657a111000000048e47328100000004aad0c30100000003ef61be3100000003442962f100000002bd1ed7e100000002fdbafbd100000001f7bc06f100000001f7b372e1000000012a2d02010000000274b70fe1000000013a5978210000000105f139310000000068c4d3e1000000013a6894410000000068cfd0610000000068c8f381000000000000000,0x1822880300000002020200000181152043000000020000,7⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,95],⟨[0],[1]⟩⟩,[(42333,.vote 4 5),(31682,.vote 5 6),(9062,.vote 6 7),(4041,.wait 5 6 5),(2021,.successor 6),(4420,.late 1 8),(6441,.late 1 9)],0x10000000beb62bd110000000b49dc2ca10000000ac4eab8610000000aaf3a4aa10000000983562a810000000bd5ba4e110000000aaf4249610000000a9991dba1000000096dadbb8100000007002d0ec100000006ea849fc10000000603424b010000000540231f010000000540231f01000000047d03f301000000047d03f30100000003f3b7060100000004721e6da10000000278493c010000000375514bc1000000017b6dca0100000002784a12b100000000fcea180100000002784a12b100000000fcea180100000000fceac3c1000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,127],⟨[0],[1]⟩⟩,[(64541,.vote 4 5),(7204,.late 1 8),(21238,.late 1 9),(7017,.slope 7 8)],0x1000000196ddb700100000017b8aa80410000001640200201000000164020020100000013126494010000001640200201000000131264940100000013126494010000000fe4a926010000000f269a5d010000000bf8deef01000000125455cb010000000f269a5d010000000f269a5d010000000bf8deef010000000bf8deef0100000008cb23810100000008cb238101000000059d681301000000065b76dc0100000004c499250100000004c4992501000000032dbb6e01000000032dbb6e01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,159],⟨[0],[1]⟩⟩,[(9337,.gap 5 7),(20147,.nested 6 7),(14742,.successor 7),(15847,.late 1 6),(39926,.late 1 9)],0x10000002d8214a7810000002a28c6a1a100000027466700810000002a16ec208100000023db3e79810000002a16ec208100000023db3e798100000026abc39981000000207015f281000000207015f2810000001ef5b3cc210000001acf0bb2810000001763e32b810000001763e32b8100000013f8baa48100000013f8baa48100000012c37201c100000012c377800100000008718f60010000001954a8a1c10000000e12950c210000000e1299a00100000005a10a40010000000e12950c2100000005a106968100000005a10a4001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,191],⟨[0],[1]⟩⟩,[(16097,.nested 6 7),(8049,.successor 7),(23842,.late 1 7),(52012,.late 1 9)],0x100000047dddbaf41000000434fe1c0010000003f63a865410000003f63a8654100000036e9751b410000003f63a8654100000036e9751b4100000036e9751b410000002e6f41d1410000002e6f41d141000000274e79a70100000038d68c2f81000000305c58e581000000305c58e58100000027e2259b8100000027e2259b8100000020c15d714100000013a73cd3810000000ebd6e890100000020c14c5a410000001890f9b8e10000000ebd5fe30100000009d395420100000009d398eb81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,223],⟨[0],[1]⟩⟩,[(11136,.vote 6 7),(29621,.gap 5 7),(59242,.late 1 9)],0x100000031a7f441010000002e195383410000002b0906e3010000002e587d920100000027b99034010000002e587d920100000027b99034010000002b0906e301000000246a198501000000246a1985010000001f72e77e810000001dcb2c27010000001a7bb578010000001a7bb57801000000172c3ec901000000172c3ec90100000013dcc81a010000001a7bb578010000000d3ddabc0100000022351fbb0100000013dcc81a0100000018d3fa20810000000d3ddabc01000000069eed5e01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,3,31,31,255],⟨[0],[1]⟩⟩,[(13709,.vote 6 7),(9136,.successor 0),(9136,.nested 6 7),(68019,.late 1 9)],0x100000044ae4dc8510000004418e01a610000003d843aa1810000003f93a9a65100000037f83925810000003f9470cc8100000037f839258100000037fd1fc901000000306315c001000000306315c00100000029128f4b8100000037e49e9781000000304a948e81000000304a948e8100000028b08a858100000028b08a85810000002157d900810000001bdab2fc0100000014c359fb010000002198fa9601000000195b93430100000016ce1e1b010000000f34141201000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated50 : group50.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group51 : List Query := [
  ⟨⟨[0,0,1,1,7,3,31,35],⟨[0],[1]⟩⟩,[(48242,.vote 4 5),(25879,.late 1 7),(25879,.late 1 8)],0x10000002b620fdb0100000028467917c1000000259940f101000000259940f1010000001fd0720701000000259940f1010000001fd07207010000001fd07207010000001a07a31d010000001910d5f6010000001348070c010000001a07a31d0100000017233ba80100000017233ba8010000001348070c010000001348070c010000000e7605490100000008ad365f0100000005c8ceea010000000e760549010000000b919dd4010000000b919dd40100000008ad365f0100000008ad365f0100000005c8ceea01000000000000000,0x1000000000,5⟩,
  ⟨⟨[0,0,1,1,7,3,31,39],⟨[0],[1]⟩⟩,[(48151,.vote 4 5),(25924,.late 1 7),(25924,.late 1 8)],0x10000002b755fb401000000285866c90100000025a9fd9c0100000025a9fd9c010000001fde9b840100000025a9fd9c010000001fde9b84010000001fde9b84010000001a13396c01000000191bfe680100000013509c50010000001cf8ea7801000000172d886001000000191bfe680100000013509c500100000013509c50010000000e7c753c0100000008b113240100000005cb6218010000000b96c4300100000008b113240100000008b113240100000005cb621801000000000000000,0x200000000,5⟩,
  ⟨⟨[0,0,1,1,7,3,31,43],⟨[0],[1]⟩⟩,[(47864,.vote 4 5),(26068,.late 1 7),(26068,.late 1 8)],0x10000002bb32c04010000002891c5cd0100000025df8c8c0100000025df8c8c01000000200bed140100000025df8c8c01000000200bed1401000000200bed14010000001a384d9c0100000019a3241001000000136c1390010000001d221d580100000019a3241001000000174e7de001000000136c1390010000001464ae24010000000e910eac0100000008bd6f340100000005d39f78010000000ba73ef00100000008bd6f340100000005d39f7801000000000000000,0x200000000,5⟩,
  ⟨⟨[0,0,1,1,7,3,31,47],⟨[0],[1]⟩⟩,[(48165,.vote 4 5),(25917,.late 1 7),(25917,.late 1 8)],0x10000002b725ea90100000028559cd54100000025a7631b0100000025a7631b010000001fdc678d0100000025a7631b010000001fdc678d010000001fdc678d010000001a116bff01000000197d1fa401000000134f4684010000001f23081b41000000197d1fa401000000191a421201000000134f46840100000014467071010000000e7b74e30100000008b079550100000005cafb8e0100000008b079550100000005cafb8e01000000000000000,0x200000000,5⟩,
  ⟨⟨[0,0,1,1,7,3,31,55],⟨[0],[1]⟩⟩,[(53675,.vote 4 5),(23163,.late 1 7),(23163,.late 1 8)],0x100000026d47b2f01000000240c63a8c100000021a7156d0100000021a7156d010000001c79afab0100000021a7156d010000001c79afab010000001c79afab01000000174c49e901000000166f639e010000001141fddc010000001c1b03d40100000016c7bfbc01000000174c49e901000000121ee427010000001141fddc010000000cf17e650100000007c418a301000000052d65c20100000007c418a301000000052d65c201000000000000000,0x1000000000,5⟩,
  ⟨⟨[0,0,1,1,7,3,31,63],⟨[0],[1]⟩⟩,[(53415,.vote 4 5),(23293,.late 1 7),(23293,.late 1 8)],0x1000000270c45690100000024402ec54100000021d76f5b0100000021d76f5b010000001ca2994d0100000021d76f5b010000001ca2994d010000001ca2994d01000000176dc33f0100000016e87aa401000000115ac984010000001ca2994d01000000176dc33f01000000176dc33f010000001238ed31010000001238ed31010000000d0417230100000007cf4115010000000534d60e010000000534d60e01000000000000000,0x1000000000,5⟩,
  ⟨⟨[0,0,1,1,7,3,31,95],⟨[0],[1]⟩⟩,[(52898,.vote 4 5),(22382,.vote 5 6),(7990,.wait 5 6 5),(16730,.late 1 8)],0x1000000104fc08e610000000f594fa3410000000e914436410000000e6661c3c10000000c9d2ccf010000000f55b2e2610000000d97368a410000000d6c5417c10000000ba31f230100000008b4fe008100000007baf0548100000006c0ea8a0100000005c6dcde0100000005c6dcde0100000004cccf320100000004cccf320100000003d2c18601000000071db7c72100000003bd4c5c0100000001f4137681000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,3,31,127],⟨[0],[1]⟩⟩,[(1091,.successor 0),(28218,.nested 4 5),(14109,.successor 5),(56582,.late 1 8)],0x100000033a697e8a10000003277639ac1000000318a2814810000002b9ea239a100000027d04ad6510000002cf0c413410000002a4703874100000024e3d6120100000020ee813a8100000017bbcfb70100000012fca62c010000002aef34c7810000002196b27ac1000000238f463b810000001adef52f0100000012fca62c010000000e3d7ca1010000000e3d7ca101000000097e531601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,3,35],⟨[0],[1]⟩⟩,[(10471,.gap 3 5),(19895,.nested 4 5),(15183,.successor 5),(14398,.late 1 4),(40052,.late 1 7)],0x10000002472b88d01000000268c0f1ec100000025fbe3cbc10000001fc0a5d6810000001e929161210000001863c55ad100000018165eb2c10000001394fe6a8100000012875d25c1000000128762a401000000085685fd010000001e928af88100000019038c78c100000012875bed410000000de58567210000000de589fb01000000058f03fe0100000012875bed410000000de58567210000000856807ec1000000058f005481000000058f03fe01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,3,39],⟨[0],[1]⟩⟩,[(9352,.gap 3 5),(20144,.nested 4 5),(14748,.successor 5),(15828,.late 1 4),(39928,.late 1 7)],0x10000002540d6aa010000002721aaa78100000026758afc01000000206dd970010000001ef4761c0100000019000d160100000018c391b00100000013f777280100000012c2b4300100000012c2b430010000000871377c010000002110c3fb010000001953a6740100000013b2d6cc010000000e120724010000000e1207240100000005a0cfa8010000000e1207240100000005a0cfa80100000005a0cfa801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,3,43],⟨[0],[1]⟩⟩,[(24825,.nested 4 5),(12413,.successor 5),(9659,.late 1 5),(53103,.late 1 7)],0x1000000315e43d0210000002ea3e165410000002d79ae62c100000029504777410000002461584f010000002ba6c838d1000000276968cb4100000023400625810000001e5116fd410000001230ac27810000000da482080100000027695543410000001e5105e6410000001e51071ec100000016bcc4e1e10000000da473620100000009184cec010000000da478e0410000000918509581000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,3,47],⟨[0],[1]⟩⟩,[(24304,.nested 4 5),(12152,.successor 5),(10505,.late 1 5),(53038,.late 1 7)],0x100000031bd3626010000002ef139a6610000002db17e1b01000000299e7a6301000000248e016a010000002c482ba1a10000002835bfb5010000002386c5b8010000001e764cbf0100000012470808010000000db54606010000002835bfb5010000001e764cbf010000001ffc346b8100000016d8b7ba810000000db546060100000009238404010000000923755e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,3,55],⟨[0],[1]⟩⟩,[(14513,.vote 4 5),(28496,.gap 3 5),(56991,.late 1 7)],0x1000000263711550100000025fa5158610000002307d1b8010000002307d1b8010000001e40f5f601000000197a043b01000000164ac49e01000000164ac49e01000000131b850101000000197a12e1010000000cbd05c70100000029667765c100000020e86cd501000000197a1a3401000000131b93a70100000017e281b8810000000cbd0d1a01000000065e8de001000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated51 : group51.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group52 : List Query := [
  ⟨⟨[0,0,1,1,7,3,63],⟨[0],[1]⟩⟩,[(34711,.vote 4 5),(6292,.nested 0 1),(6292,.nested 4 5),(52704,.late 1 7)],0x10000002bd8ca72a10000002c4eddaa010000002800166701000000262f0c1c0100000021ef35c80100000026548cf081000000227638c50100000020b42ecf010000001c6558260100000015cd748a01000000104396e80100000020ac70630100000019c20af3810000001a328d7101000000136da8d60100000011ab9ee0010000000bc7bf4001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,5,1],⟨[0],[]⟩⟩,[(15252,.height 6),(28402,.vote 1 2),(12152,.vote 4 5),(18620,.vote 5 6),(3075,.both 1 2),(4748,.both 3 4),(7597,.nested 4 5),(10155,.nested 5 6)],0x10000000d2b5298210000000b74bfe3010000000a717297710000000c8acb043100000009af06d8e10000000a6be41fe10000000767b6c1a100000009344bb12100000006d5e6880100000005b23e7301000000036af198810000000755f26aa100000005207469c1000000049144e27100000002d925e3c100000002d9214fe10000000123a7160100000007790f2a2100000005b238538100000007fc2eac3100000005b23e0be1000000054b743ce1000000036aedf4a1000000053782e421000000036af1460100000002d91cbc010000000123a36c8100000004914466b100000002d9257ca1000000025e6a54e10000000123aa6d010000000123a6c381000000000000000,0x5c8000401400000,5⟩,
  ⟨⟨[0,0,1,1,7,5,2],⟨[0],[1]⟩⟩,[(17029,.vote 1 2),(2588,.vote 3 4),(23330,.vote 4 5),(35177,.vote 5 6),(151,.successor 0),(2042,.both 3 4),(3267,.nested 4 5),(5085,.both 5 6),(11331,.late 1 7)],0x10000000a8b50ae910000000996bd02c100000008ed5e6d71000000092c8878b1000000080fe8348100000008ea37e40100000006d6b28e0100000007056eaa8100000005e899366100000004eb478a210000000372fb976100000004c7df1bc100000003afd0fa110000000353bf8c3100000002759eeea10000000275a641a1000000017ac8f52100000002b7d73d1100000002cbdd225100000002e228da9100000001a8f3341100000001783e570100000001398e6831000000007d69ad210000000178449fc1000000007d6afcc1000000007d6ea641000000000000000,0xc7605ea00000000000006db40002e40000548000000,8⟩,
  ⟨⟨[0,0,1,1,7,5,3],⟨[0],[1]⟩⟩,[(19558,.vote 1 2),(1075,.vote 3 4),(21234,.vote 4 5),(27719,.vote 5 6),(3261,.both 3 4),(5217,.nested 4 5),(8121,.both 5 6),(13815,.late 1 7)],0x10000000c1f6182010000000ac343ae410000000a244db4c10000000a7b5f228100000009038d237100000009ee806271000000079298c67100000007dd39fff10000000690d113c10000000578b61ac100000003984223e100000005cec6f7f100000004a2f4181100000003a48b027100000002bc4b659100000002bc5921310000000167f7c2a100000004846eaa410000000417a9fa4100000002a6b59d410000000258e9cbe100000001f4cab43100000000c8529ea10000000222db6db100000000c8448ea100000000c84f8b21000000000000000,0x2c80000017a8005000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,5],⟨[0],[1]⟩⟩,[(4666,.vote 1 2),(19913,.vote 4 5),(12168,.vote 5 6),(8469,.both 1 2),(6890,.both 3 4),(11024,.nested 4 5),(14737,.nested 5 6),(22133,.late 1 7)],0x1000000102de8e5a10000000c78a27cd10000000c663739e100000013528030310000000e0d75a5610000000cc73527c10000000917c28d810000000e5179630100000009eb61c341000000084421b4b100000004f5add7810000000bed3a79d100000007707b88c100000007bfd53b510000000422093551000000042209355100000001a733d8010000000cb5b0d0310000000844403161000000088843ef0100000004f5c63b4100000004222018b100000001a746278100000007bfde59b1000000042210cea10000000466148c4100000001a739ec4100000001a739ec41000000000000000,0x1e003604040010,6⟩,
  ⟨⟨[0,0,1,1,7,5,7],⟨[0],[1]⟩⟩,[(18258,.vote 1 2),(1758,.vote 3 4),(24286,.vote 4 5),(26688,.vote 5 6),(2921,.both 3 4),(4673,.nested 4 5),(7274,.both 5 6),(14144,.late 1 7)],0x10000000cafd01b510000000b52c3cee10000000a9da7fd310000000b0f561891000000099773a8710000000a8e702311000000080c40b911000000086db162d10000000711519f6100000005e3cd81b10000000402d0fec100000005fe0aa9c100000004b25c4fe100000003f4832d4100000002f1d984f100000002f1e7409100000001a7b2644100000003cc834991000000021a3a72a100000001c08f871100000000b36c3641000000020bf4c1f100000000b362062100000000b36d02a1000000000000000,0x5c8000000ba802800000,6⟩,
  ⟨⟨[0,0,1,1,7,5,9],⟨[0],[1]⟩⟩,[(12587,.vote 1 2),(9747,.vote 3 4),(29149,.vote 4 5),(29434,.vote 5 6),(1984,.nested 4 5),(4159,.both 5 6),(12939,.late 1 7)],0x10000000d8064baf10000000c3ff49c810000000b94a844a10000000bca2cf7110000000abc48f3410000000c1b53094100000009257512e1000000095354874100000007c175d1e1000000057eae4c91000000049db8672100000004a40f3631000000045d1b2631000000036aa76c610000000323b35c6100000002fa56d6310000000207e31c6100000002f7d509910000000209da2f910000000237b9a3f100000001a9cc7cc1000000008df22e6100000000d4dc3001000000008de82001000000000000000,0x6980000000074c00240000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,11],⟨[0],[1]⟩⟩,[(14779,.vote 1 2),(7408,.vote 3 4),(33667,.vote 4 5),(30351,.vote 5 6),(569,.nested 4 5),(1192,.both 5 6),(12035,.late 1 7)],0x10000000d2b9c97c10000000be6d38be10000000b477f01010000000b560169c10000000a5d449d210000000bd3499ec10000000922a3acc1000000092ac76a4100000007ce629281000000063a459081000000050b92210100000005557bcf01000000040ae9f441000000040ae9f44100000002c2d9ca0100000003a52b3381000000027174630100000000958c5241000000007a0569810000000028a95b010000000028b2b381000000000000000,0xed30000000000007b4c0000900001d200000200000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated52 : group52.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group53 : List Query := [
  ⟨⟨[0,0,1,1,7,5,13],⟨[0],[1]⟩⟩,[(13972,.vote 1 2),(8686,.vote 3 4),(31919,.vote 4 5),(25251,.vote 5 6),(2048,.nested 4 5),(4294,.both 5 6),(13829,.late 1 7)],0x10000000e608089010000000ced26aec10000000c3611fca10000000c705439a10000000b38884d510000000cd4d9ea0100000009bd8cac0100000009fef7078100000008529b3ac100000005ef9949a100000004f9e3a14100000004f2e0dde100000004a9a2dde100000003a1de07c10000000358a007c1000000033b6cdde10000000233a807c1000000024a2aec6100000001b7a3238100000000929391c100000000dbba000100000000927c0001000000000000000,0xd3000000698000090001000,6⟩,
  ⟨⟨[0,0,1,1,7,5,15],⟨[0],[1]⟩⟩,[(15426,.vote 1 2),(7979,.vote 3 4),(33226,.vote 4 5),(28286,.vote 5 6),(909,.nested 4 5),(1905,.both 5 6),(12268,.late 1 7)],0x10000000d3b6f08410000000bfefb91f10000000b5c915a710000000b7515e5c10000000a77a476110000000bdc718441000000091e767c4100000009337a616100000007cdfc6fa1000000060f72cb7100000004f2fa78e1000000056901e551000000042002df91000000042002df9100000002db055ea1000000037d7827d10000000258fccba100000000c3060cc1000000004100e1a10000000041044981000000000000000,0x1a6000000034c00120024000010000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated53 : group53.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [0,0,1,1,7,3,31,31,95,191,0,0,0] [0,0,1,1,7,5,15,15,0,0,0,0,0] 10 .many := by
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
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H3_R1_H3_R1.H2 := by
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
