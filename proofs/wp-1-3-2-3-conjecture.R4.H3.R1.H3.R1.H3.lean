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
def tree0 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,7,5,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,5,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,5,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,5,37],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,5,39],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,5,45],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,5,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,5,55],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,5,63],true⟩ [⟨[],[0]⟩]],.split [.leaf ⟨[0,0,1,1,7,7,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,7,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,9],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,1,7,7,11,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,11,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,11,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,11,3],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,11,5],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,11,7],true⟩ [⟨[],[0]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.split [.reserve,.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [0,0,1,1,7,5,15,15,0,0,0,0,0] [0,0,1,1,7,7,11,7,0,0,0,0,0] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,0,1,1,7,5,15],⟨[],[0]⟩⟩,[(19108,.height 6),(10616,.height 7),(30830,.vote 2 3),(8459,.vote 5 6),(3387,.vote 6 7),(19108,.both 2 3),(8493,.nested 5 6)],0x100000015955777e100000014de28cba10000000ea0287d610000000d989cfea100000017743ef4010000000e77f495e100000013100cee010000000bca8121010000001524bbcc210000000ca9d8b8410000000849a88801000000067fe9ea010000000f4349d0c100000007e8dcde410000000ce3d6eb2100000005eea61be1000000038f2db801000000025f73d001000000071e41cd81000000025f652a01000000025f777981000000000000000,0x200000,5⟩,
  ⟨⟨[0,0,1,1,7,5,23],⟨[],[0]⟩⟩,[(6807,.height 6),(12683,.height 7),(55236,.vote 2 3),(4592,.vote 4 5),(9111,.vote 5 6),(4796,.vote 6 7),(434,.both 2 3),(6341,.both 4 5)],0x10000001157e485010000000f22918b910000000f462084b10000000d332d64610000000cd74756d10000000c110032110000000bc8553d8100000008d44a65010000000906d63bf100000007806ff1d1000000099eeac431000000063fdafd0100000006be3fd2b100000005fb7ce56100000003b331e55100000002f06c8f21000000057209b8a100000002d5ba220100000003cdc0f2a100000001857fea01000000018580d821000000000000000,0x4000000,5⟩,
  ⟨⟨[0,0,1,1,7,5,31],⟨[],[0]⟩⟩,[(9970,.height 6),(9970,.height 7),(48153,.vote 2 3),(24317,.vote 5 6),(7592,.vote 6 7)],0x1000000152ba2c20100000012f125d60100000010b6a8ea010000000e7c2bfe010000000e7c2bfe010000000c41af120100000011ae03ab010000000d3909d3010000000d5eed88010000000afe8ce70100000007ccb53a0100000006af76c4010000000592384e010000000474f9d8010000000474f9d8010000000357bb62010000000357bb6201000000023a7cec01000000023a7cec01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,5,37],⟨[],[0]⟩⟩,[(24300,.height 4),(39191,.height 7),(2722,.gap 4 6),(21617,.nested 5 6),(12170,.successor 6)],0x100000030ea9266d100000029d2146dd10000002b87fe8c81000000246f809381000000294596a6410000002138145f610000001ba1187bd1000000163e84a1810000001a2c1ba9410000001421ef59410000001421ffd401000000090f49cb010000002137f629010000001b2dcce6410000001421df7ac10000000f196726e10000000f1974e281000000060a276e010000001421f573c10000000f19797661000000090f40a341000000060a2b1781000000060a361401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,5,39],⟨[],[0]⟩⟩,[(25462,.height 4),(39090,.height 7),(1813,.gap 4 6),(21819,.nested 5 6),(11816,.successor 6)],0x100000031d35c77910000002a9c837f910000002c3301d88100000024fc28e08100000029a85ebc41000000218785e5a10000001c2ed18f91000000168e76f0810000001ad2bed741000000145214c9c100000014523041010000000924f23a0100000023d0c6cd610000001b6ee728c100000015562ec9610000000f3d8f22210000000f3da605810000000618a17c010000000f3da171a100000006189dd2810000000618b02201000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,5,45],⟨[],[0]⟩⟩,[(20390,.height 5),(52278,.height 7),(18222,.nested 5 6),(9111,.successor 6)],0x10000003df0a5c2010000003612c42b41000000354f43f3810000002d30379f81000000303e387e8100000026982bbb010000002fe542a65100000026c18a8d0100000029cf8ca48100000020297ea881000000134c1234010000000e790da70100000029cf8ca48100000020297ea8810000002029811981000000181f1fe8c10000000e790da70100000009a6091a010000000e7918a38100000009a6106d01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,5,47],⟨[],[0]⟩⟩,[(21043,.height 5),(52227,.height 7),(17820,.nested 5 6),(8910,.successor 6)],0x10000003e4c6dda01000000365be30a81000000359cb2f3010000002d6c6d710100000030692dcf0100000026ba881e01000000307e94530100000026f80b30010000002a9a0ac701000000204625dd01000000135d3cbc010000000e85ed8d010000002a9a0ac701000000204625dd0100000021e343eb8100000018349e3a810000000e85ed8d0100000009ae9e5e0100000009aead0401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,5,55],⟨[],[0]⟩⟩,[(1780,.height 4),(66073,.height 7),(32147,.gap 4 6)],0x100000033f72c4e010000002c61e217010000002f189f5c810000002783552581000000294f32fa0100000023b8b3b3810000001d374da9010000001858c0b7810000001a249e8c01000000148e1f45810000001e11447d010000000ef79fff01000000305888f1c100000026734fb2010000001d89746c0100000016271751010000001bf08eb0010000000ec4ba36010000000795518a01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,5,63],⟨[],[0]⟩⟩,[(64594,.height 7),(35406,.vote 5 6)],0x1000000409613471100000039a7b26c010000003877ce0901000000313fc173010000003288581a010000002a07b4dd01000000326fa5d6010000002a07b4dd010000002b504b840100000022cfa847010000001ce032580100000015a825c20100000024183eee010000001ce03258010000001ce032580100000015a825c20100000015a825c2010000000e70192c01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,7,0],⟨[],[0]⟩⟩,[(34148,.height 7),(5341,.gap 4 6),(28119,.nested 5 6),(32392,.nested 6 7)],0x10000001cd48091c1000000181bd59fc1000000181bd59fc100000013632aadc100000013632aadc10000000f739f290100000013a3c86d410000000f83ec22410000000f83ec22410000000c2d2f448100000004700a6a81000000025b37d4010000000b6be4d88100000008a42f948100000001fa929e0100000000647aa8010000001ade1b49c10000001657adabc10000001657adabc100000011d1400dc100000011d1400dc10000000e13f1dd010000001211ddcd410000000e243ed6410000000e243ed6410000000affbf4c810000000374d7c68100000001924284010000000a3e74e08100000007db3a448100000001319d4e01000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,7,0],⟨[0],[]⟩⟩,[(19343,.height 6),(13127,.vote 4 5),(38995,.vote 5 6),(6022,.both 3 4),(9635,.nested 4 5),(12879,.nested 5 6)],0x100000010673f947100000010a89534010000000e2fb882a10000000e2fb882a10000000c47f49cc10000000c0c1f28a10000000a32e316610000000a32e3166100000008ab3b0d41000000073964385100000004559ad6810000000680835f01000000039cb57851000000039cba0c310000000171df80010000000bb70f484100000009e6d1d4710000000a2827740100000008683a82a100000008683a82a10000000739665cc10000000644a128a1000000052454d661000000052454d66100000004559c8d41000000039cb578510000000171dbd681000000039cc0c4810000000171e4e0410000000171e889c1000000000000000,0x600000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,0,1,1,7,7,1],⟨[],[0]⟩⟩,[(35999,.height 7),(19113,.vote 5 7),(11111,.gap 4 6),(8889,.nested 5 6),(24888,.nested 6 7)],0x10000001e3bff24c10000001af86aa3c10000001a0d30b2c100000016b9436fc100000016b9436fc100000012a0427041000000131f60dba10000000fa55069a10000000fa55069a10000000c6ad436610000000b2ce8940100000006355ea9810000000c6ae685e10000000773580781000000063570f901000000027bc6ca0100000011094f7bc10000000e080bacc10000000e080bacc10000000b2cee12410000000a6e2918a10000000831fc0ba10000000831fc0ba10000000635633d6100000006355ea981000000027bb824010000000635758ce1000000027bca7381000000027bc6ca01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,2],⟨[],[0]⟩⟩,[(26901,.height 7),(14405,.vote 5 6),(19010,.vote 6 7),(8374,.both 4 5),(13399,.nested 5 6),(17911,.nested 6 7)],0x100000018979e9c61000000155fcc7c61000000172af6c20100000013bad1e7a1000000128fe5db6100000011147237410000000f811435810000000e2f2e70610000000d2ef665e10000000c0e74e5410000000a0c0154d1000000060738b281000000090ad4900100000005060c02510000000505fe46b100000002026974010000000e201c38010000000bb12c17a10000000a0c0121410000000726bd5a6100000006073889410000000505f9b2d1000000020265ca81000000050602a70100000002026cf441000000020261f7c1000000000000000,0x500,4⟩,
  ⟨⟨[0,0,1,1,7,7,3],⟨[],[0]⟩⟩,[(24026,.height 7),(15516,.vote 5 6),(25015,.vote 6 7),(7479,.both 4 5),(11967,.nested 5 6),(15997,.nested 6 7)],0x100000015ec63db710000001317013d4100000013cc432261000000119f0501d100000010940a73110000000f4124bad10000000dd8e371110000000cab1aaab10000000bc643e7310000000ac497d6e100000008f91cba11000000056248938100000008136af3e1000000047c971ed1000000047c89633100000001cb6c4e010000000a7153c9d100000008f929a9d100000006631f99b1000000056252ece1000000047c8df71100000001cb6ff781000000047c91bf1100000001cb72fde100000001cb680161000000000000000,0x20000,4⟩,
  ⟨⟨[0,0,1,1,7,7,5],⟨[],[0]⟩⟩,[(22607,.height 7),(12457,.vote 2 3),(11851,.vote 5 6),(11083,.vote 6 7),(8650,.both 2 3),(7038,.both 4 5),(11260,.nested 5 6),(15052,.nested 6 7)],0x10000001292ce596100000010869e5d410000000e188c69210000000caa399ca100000013007ea1410000000e5a8674610000000d0d3e782100000009499eb9a10000000dfedac3a10000000a21c350c100000008718617710000000510e6d60100000007995128410000000438b36af10000000438c5ba7100000001b04cf2010000000c3f4ad94100000008717925610000000815cd74a10000000510dc7ac10000000438c5ba7100000001b04cf2010000000438b8c86100000001b04296c100000001b0513cc1000000000000000,0x4000,4⟩,
  ⟨⟨[0,0,1,1,7,7,7],⟨[],[0]⟩⟩,[(13642,.height 7),(40766,.vote 2 3),(16677,.vote 5 6),(8790,.vote 6 7),(4247,.both 4 5),(6795,.nested 5 6),(9083,.nested 6 7)],0x10000000cac1398f10000000b1bf19d610000000ae722bfe10000000969c40b910000000969c40b9100000008a958d9d100000008c90df7b100000006af77e5b100000006af77e5b1000000061d2ca2e10000000518556251000000030e9704810000000495e950e1000000028c29d151000000028c2e65310000000104de3a0100000005184f0ed1000000030e91f4e1000000028c29d1510000000104da9081000000028c2ca5910000000104dcd3e10000000104e07d61000000000000000,0x1a00808000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,9],⟨[],[0]⟩⟩,[(10977,.height 7),(36658,.vote 2 3),(6106,.vote 4 5),(22181,.vote 5 6),(16325,.vote 6 7),(2504,.nested 5 6),(5249,.both 6 7)],0x10000000c46efe9110000000b0eb8e9010000000a5d373d610000000923294a610000000923294a6100000008529b683100000009e53980c1000000075b0a3721000000075b0a37210000000632e53a2100000003f194ab71000000036ed0a0e100000003b66d17d100000002952b0f8100000001f6ad11d1000000015dd5a3a100000003bef8207100000002929e7a7100000002929e7a710000000219644f4100000000b32559a100000000b3199c01000000000000000,0xd3000009000ecc0000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,0],⟨[],[0]⟩⟩,[(34552,.height 8),(28872,.gap 5 7),(3530,.both 6 7),(33046,.nested 7 8)],0x10000001debd6a7010000001922ef36810000001922ef3681000000145a07c601000000145a07c6010000000f988ca3a1000000176bc25f1100000012aee26a11000000129bf22a810000000de1e3564100000005f7e52661000000047601b2e10000000ca30b0ea10000000b780cd09100000003db3929a100000002b8c55d410000000ce087cf71000000091dd68191000000017ac2ad5100000007206ac80100000000562c8c010000001c11e1a5010000001774107a810000001774107a8100000012d63f500100000012d63f50010000000e3fda73a100000015f265ec0100000011609c3d01000000114dabfd710000000cbeb36f3100000004f55f8261000000039e9254e10000000b756f24a10000000a8cea3a810000000303c9cba1000000020c6c45410000000bbd57e8610000000825bce08100000000d8d59841000000067411b001000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,0],⟨[0],[]⟩⟩,[(23333,.height 7),(9786,.vote 4 5),(6073,.vote 5 6),(25866,.vote 6 7),(465,.successor 3),(6037,.nested 4 5),(12653,.both 5 6),(15787,.nested 6 7)],0x10000001797afe401000000177d145e01000000147de745c1000000147de745c100000011a9e838d100000014f89210c100000011fc4ec44100000011edc456410000000f4efc4ce10000000b5c5d7bb1000000097388c6710000000aaea31841000000086eed76e100000006bf1ee951000000050f5799a10000000a0bd48d11000000086ef1f5b1000000043776b0e100000004377b59e100000001afc91c01000000114b9ba1410000000f28c258010000000f0e26d2010000000ce6de47c10000000ce6de47c10000000aeac3c8d10000000e0e5ab2410000000c0efb64510000000bd9c469310000000a12e0edd100000005e736a0f1000000050f53ce61000000059f47c441000000043776b0e10000000287a8235100000001afc561a1000000063396a171000000050f5edbc100000001afc90b2100000001afccc581000000000000000,0x400000,4⟩,
  ⟨⟨[0,0,1,1,7,7,11,1],⟨[],[0]⟩⟩,[(33748,.height 8),(1280,.vote 7 8),(27763,.gap 5 7),(5172,.both 6 7),(32037,.nested 7 8)],0x10000001b446197c100000018b05f30c100000016e61431410000001405aff5010000001405aff5010000000f65e0f781000000175fa2794100000012c5439ae100000012af831e610000000e1a945f2100000005fac203810000000499b4eea10000000b8f6cbc010000000ab3a560010000000361fffc8100000002707824010000000daa120cc100000009d5b76901000000020181288100000006f86b86010000000061e77a0100000016c6d9cec1000000124d1e5001000000124d1e50010000000dde430f8100000015a710d441000000113da5b2e10000001127e536610000000cc3ea342100000004d50b958100000003a4f23da10000000a38c29101000000098deef201000000026d3d4b8100000001aca930010000000c5367e1c100000008b000fb01000000013db2348100000006349c9201000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,11,2],⟨[],[0]⟩⟩,[(12106,.height 5),(30480,.height 8),(8195,.vote 5 6),(19154,.vote 7 8),(414,.successor 4),(11277,.both 6 7),(18374,.nested 7 8)],0x10000002879d2e511000000238a3802b100000024cf30ef610000001f95382ee10000001e71da7b710000001a2d61c3e10000001e72f1af810000001a643e568100000019a952251100000015a59e7cb100000011230841f10000000d877f9f1100000011230b58410000000d878231a10000000ad2bd4611000000081e18922100000010ebcffb110000000d8788c6d100000006c3c4636100000006c3c6f60100000002b4b5fc01000000180090e6e10000001420f3246100000010415bad7100000010ebc1e8410000000d877d0c710000000904e64df100000006c3b8a9110000000904e9644100000006c3bb3ba1000000040ef6501100000002b4ac9a210000000aa3654bb1000000081e1dd64100000002b4b3ed2100000002b4b5fc01000000000000000,0x20,3⟩,
  ⟨⟨[0,0,1,1,7,7,11,3],⟨[],[0]⟩⟩,[(11781,.height 5),(29663,.height 8),(10100,.vote 5 6),(2877,.vote 6 7),(16321,.vote 7 8),(403,.successor 4),(10974,.both 6 7),(17882,.nested 7 8)],0x1000000280cc7f6210000002363618761000000239cffaf110000001f86b557910000001e5c10ad010000001a272f99f10000001e98be13b10000001aa5e56db100000019d4f6de0100000015ecd3cb4100000010ffbdcb210000000da6164aa100000010ad770c010000000d2aa626b10000000a888444e100000007e667adc100000010777953610000000d2a8328e100000006954194710000000695491b0100000002a21d3e0100000013f22ac0f1000000102d2581d1000000116e8096010000000e067c114100000009196611210000000710cd2fa100000008c71f520100000006955d0bb100000003f33b29e100000002a22d31c10000000a5a3ea62100000007e64baf8100000002a21738c100000002a21d3e01000000000000000,0x8,3⟩,
  ⟨⟨[0,0,1,1,7,7,11,5],⟨[],[0]⟩⟩,[(10242,.height 5),(10242,.height 6),(10242,.height 7),(10242,.height 8),(23229,.vote 5 6),(15973,.vote 6 7),(19828,.vote 7 8)],0x100000026eae20c010000002256c774010000002256c774010000001dc2acdc010000001dc2acdc01000000192e924401000000200cba28010000001b789f90010000001b789f900100000016e484f80100000010065d14010000000dbc4fc8010000000e7fa98c010000000b72427c01000000092835300100000006de27e4010000000ee1566e010000000b72427c0100000005b9213e0100000005b9213e01000000024a0d4c0100000012506a60010000000ee1566e01000000112b63ba010000000dbc4fc80100000008032e8a0100000006de27e40100000007a181a80100000005b9213e01000000036f13f201000000024a0d4c0100000006de27e401000000024a0d4c01000000024a0d4c01000000000000000,0x100,3⟩,
  ⟨⟨[0,0,1,1,7,7,11,7],⟨[],[0]⟩⟩,[(6325,.height 5),(12877,.height 6),(9965,.height 7),(9965,.height 8),(23215,.vote 5 6),(16803,.vote 6 7),(17936,.vote 7 8),(2912,.nested 5 6)],0x1000000258a1e6e01000000212a8b1a01000000212a8b1a010000001ccaf7c6010000001ccaf7c6010000001880387a010000001ef0576c010000001a90c418010000001a90c41801000000164604cc010000000f9769c2010000000d5d3614010000000e1b474e010000000b2302660100000008e8ceb80100000006ae9b0a010000000e50a7db010000000b2302660100000005918133010000000591813301000000023a33ae010000000e7a4feb010000000d5d36140100000007cbb4e10100000006ae9b0a01000000076cac4401000000059181330100000003574d8501000000023a33ae0100000006ae9b0a01000000023a33ae01000000023a33ae01000000000000000,0x88,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [0,0,1,1,7,5,15,15,0,0,0,0,0] [0,0,1,1,7,7,11,7,0,0,0,0,0] 12 .minima := by
  have v := (Vetted.join (Vetted.all validated1) (Vetted.join (Vetted.all validated2) (Vetted.all validated3)))
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .split [.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [0,0,1,1,7,5,15,15,0,0,0,0,0] [0,0,1,1,7,7,11,7,0,0,0,0,0] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [0,0,1,1,7,5,15,15,0,0,0,0,0] [0,0,1,1,7,7,11,7,0,0,0,0,0] 10 .one := by
  have v := Vetted.nil
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .split [.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,7,5,15,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,15,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,5,15,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,5,15,37],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,15,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,15,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,15,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,15,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,15,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,15,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,15,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,15,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,15,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,5,23,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,23,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,23,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,23,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,23,9],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,5,23,11],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,5,23,13],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,5,23,15],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,5,23,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,5,23,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,5,23,37],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,23,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,23,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,23,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,23,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,23,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,23,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,23,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,23,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,23,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,5,31,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,31,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,31,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,31,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,31,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,31,11],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,5,31,13],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,5,31,15],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,5,31,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,5,31,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,5,31,37],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,31,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,31,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,31,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,31,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,31,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,31,95],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,5,31,127],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,7,5,37],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,45],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,5,63],false⟩ [⟨[0,1],[]⟩]],.split [.split [.leaf ⟨[0,0,1,1,7,7,2,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,2,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,2,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,2,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,2,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,2,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,2,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,2,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,2,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,2,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,2,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,2,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,2,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,2,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,2,66],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,2,67],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,2,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,2,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,2,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,2,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,2,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,2,103],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,2,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,2,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,2,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,7,3,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,3,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,3,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,3,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,3,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,3,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,3,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,3,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,3,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,3,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,3,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,3,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,3,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,3,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,3,67],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,3,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,3,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,3,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,3,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,3,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,3,103],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,3,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,3,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,3,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,7,5,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,5,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,5,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,5,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,5,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,5,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,5,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,5,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,5,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,5,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,5,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,5,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,5,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,5,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,5,69],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,5,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,5,77],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,5,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,5,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,5,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,5,103],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,5,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,5,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,5,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,7,7,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,7,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,7,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,7,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,7,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,7,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,7,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,7,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,7,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,7,7,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,7,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,7,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,7,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,7,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,7,7,71],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,7,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,7,87],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,7,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,7,103],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,7,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,7,119],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,7,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,7,9,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,9,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,9,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,9,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,9,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,9,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,9,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,9,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,9,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,9,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,9,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,9,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,9,55],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,9,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,9,73],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,9,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,9,77],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,9,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,9,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,9,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,9,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,7,11,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,5],false⟩ [⟨[0,1],[]⟩],.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,7,5,15],true⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,1,7,5,23,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,5,23,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,23,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,23,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,23,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,23,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,23,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,23,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,23,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,23,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,23,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,23,37],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,23,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,23,45],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,23,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,23,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,23,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,23,87],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,23,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,23,119],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,23,127],true⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,1,7,5,31,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,5,31,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,31,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,31,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,31,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,31,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,31,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,31,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,31,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,31,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,31,31],true⟩ [⟨[0],[1,2]⟩,⟨[0,2],[1]⟩],.leaf ⟨[0,0,1,1,7,5,31,37],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,31,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,31,45],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,31,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,31,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,31,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,31,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,31,127],true⟩ [⟨[0],[1]⟩]],.leaf ⟨[0,0,1,1,7,5,37],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,45],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,5,63],true⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,1,7,7,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,7,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,7],true⟩ [⟨[0],[1]⟩],.split [.leaf ⟨[0,0,1,1,7,7,9,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,7,9,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,9,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,9,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,9,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,9,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,9,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,9,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,9,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,9,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,9,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,9,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,9,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,9,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,9,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,9,73],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,9,75],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,9,77],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,9,79],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,9,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,9,111],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,9,127],true⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,1,7,7,11,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,11,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,11,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,11,7],true⟩ [⟨[0],[1]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [0,0,1,1,7,5,15,15,0,0,0,0,0] [0,0,1,1,7,7,11,7,0,0,0,0,0] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,0,1,1,7,5,15,15],⟨[0,1],[]⟩⟩,[(8952,.height 7),(30934,.vote 1 2),(18194,.vote 4 5),(15721,.vote 5 6),(17921,.vote 6 7),(1465,.nested 4 5),(3071,.both 5 6),(3741,.nested 6 7)],0x1000000090ee5fe41000000080ec796410000000830a70021000000071f98e33100000009eb9f6b0100000007eb629b01000000080d4204e1000000071d6b17e100000004fd7ca95100000004b8e07e21000000057657a111000000048e47328100000004aad0c30100000003ef61be3100000003442962f100000002bd1ed7e100000002fdbafbd100000001f7bc06f100000001f7b372e1000000012a2d02010000000274b70fe1000000013a5978210000000105f139310000000068c4d3e1000000013a6894410000000068cfd0610000000068c8f381000000000000000,0x1822880300000002020200000181152043000000020000,7⟩,
  ⟨⟨[0,0,1,1,7,5,15,23],⟨[0,1],[2]⟩⟩,[(39041,.vote 1 2),(19530,.vote 4 5),(13378,.vote 5 6),(10867,.vote 6 7),(152,.successor 3),(4143,.both 5 6),(8439,.late 2 7),(4448,.late 2 8)],0x10000000cc9d002c10000000b5d7615c10000000aa8cb968100000009f11fe5f10000000c60386ae10000000a4d9baa810000000998f12b4100000008f2ae57e100000006f59a519100000005f7214921000000047be4f521000000047956dd3100000003a1daa391000000037ad65a6100000003fa14bd3100000002fb943a6100000003f9ff12f1000000027c41a971000000017dc6600100000000fe844001000000037acb719100000002fb948921000000017dca1d3100000000fe8bba6100000000fe7d1461000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,5,15,23],⟨[0,1,2],[]⟩⟩,[(671,.height 5),(671,.height 6),(4383,.height 7),(24532,.vote 1 2),(5712,.vote 3 4),(26385,.vote 4 5),(20360,.vote 5 6),(17286,.vote 6 7)],0x100000006962c280100000006962c280100000005f2c0380100000006968b5f01000000054ef51101000000054ef5110100000004ab29ea0100000003f42c36010000000363939c0100000003ba948f010000000329fbf5010000000329fbf5010000000299635b0100000002ac95e801000000021bfd4e0100000001d82ee8010000000147964e01000000017832270100000000facc1a01000000008661db0100000000732f4e01000000003997a7010000000026651a010000000026651a01000000000000000,0xf76ef3ffbec8e94369ffe3861ff84006c0001e844180005ff0000000003ddb3ffdec8e921b4fff1c2042c007000dfff0000006ffe000000,21⟩,
  ⟨⟨[0,0,1,1,7,5,15,31],⟨[0,1],[2]⟩⟩,[(39952,.vote 1 2),(22605,.vote 4 5),(13942,.vote 5 6),(5480,.vote 6 7),(4424,.both 5 6),(8848,.late 2 7),(4749,.late 2 8)],0x10000000d665b4f010000000be157e8010000000b22f20f210000000a65a213810000000d3922f3210000000b001d23010000000a41b74a21000000098db4e1010000000749002081000000065e77c90100000004b56cb62100000004b43ce48100000003e33be6a100000003b7196801000000042c5e2d81000000032f3ab101000000043efbb98100000002a75c93c100000001979c2501000000010fbd6e01000000032f3f7f01000000010fbfd501000000010fbfd501000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,5,15,31],⟨[0,1,2],[3]⟩⟩,[(46193,.vote 1 2),(19209,.vote 4 5),(12372,.vote 5 6),(4521,.vote 6 7),(4346,.both 5 6),(8693,.late 3 7),(4666,.late 3 8)],0x10000000bac28ae810000000af11766210000000a371806a10000000cf176cfa10000000ac266c8410000000a07557fe1000000095679b58100000007286862610000000641f5f2c100000004a0662bd1000000049f378c2100000003d1df198100000003a67df2410000000419b8be210000000320ff2441000000042be199a1000000029b6f9ad100000001907c6a01000000010afd9c010000000320fd1ec1000000010b03ec41000000010af54641000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,5,15,31],⟨[0,1,2,3],[]⟩⟩,[(3860,.height 5),(3860,.height 6),(3860,.height 7),(72326,.vote 1 2),(4174,.vote 5 6),(74,.vote 6 7),(8332,.both 1 2),(3515,.gap 1 3)],0x100000008ab612ac100000004aa7ffe0100000008a9554b81000000050381aa81000000099c7579c10000000571eb4301000000040c93c5010000000456b4d2010000000670f1e98100000002dd0458010000000688284b8100000002e25a8e01000000023f181f01000000022b5a690100000002e03c900100000002282d6c01000000014b4e740100000000dcdef80100000002969ce80100000000dcdef80100000000dcdef801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,5,15,37],⟨[0,1],[]⟩⟩,[(10511,.height 6),(14715,.height 7),(20126,.vote 1 2),(27319,.vote 4 5),(14715,.both 1 2),(8409,.nested 4 5),(4204,.successor 5)],0x10000000f7096f7110000000e62cfa10100000017f89fe601000000100db80341000000121c38bac10000000bfd01230100000013f9d95c810000000cebd173e10000000a2e2e9e0100000007d4bf5501000000142c6dcaf10000000cebf612e100000011c662dc310000000a9285434100000007d4d06c0100000005df9c51010000000838f4688100000003861bf10100000005dfa0e4e1000000025971ba010000000e1a68132100000007d4d5ea410000000bc0f7438100000005dfa0e4e100000003862a9701000000025971ba010000000259756381000000000000000,0xf1308000000080000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,0,1,1,7,5,15,39],⟨[0,1],[]⟩⟩,[(9738,.height 6),(13633,.height 7),(22876,.vote 1 2),(28436,.vote 4 5),(13633,.both 1 2),(7790,.nested 4 5),(3895,.successor 5)],0x10000000e4dfe3b710000000d540e0b4100000016356f65410000000edf93fd8100000010c759e2a10000000b1b6109610000001281dcd4610000000bf8a28241000000096e96c40100000007416048010000001281dcd4610000000bf8a282410000001054a483a100000009cb6a318100000007416048010000000571083601000000079e375f010000000343d1ba010000000570ff0e41000000022d367c010000000741554b810000000570ff0e410000000343d1ba01000000022d367c01000000022d2f2901000000000000000,0x3898400000001000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,15,45],⟨[0,1],[]⟩⟩,[(4573,.height 6),(19475,.height 7),(6773,.vote 1 2),(37679,.vote 4 5),(14028,.both 1 2),(8016,.nested 4 5),(4008,.successor 5),(5447,.slope 6 7)],0x10000000eb8111b410000000db6e4210100000015994d56810000000edf97a7010000001143c682810000000b6dbe1b81000000130b2113810000000c516b640100000008278b9f0100000005ea32470100000012fcf2fd010000000b2402bf010000000f0ad2965100000008278b9f0100000005ea32470100000003acd8ef0100000007d6b8b401000000035c06040100000005995f5c01000000023d5958010000000b34685f8100000005995f5c01000000023d595801000000023d595801000000000000000,0x71964600000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,15,47],⟨[0,1],[]⟩⟩,[(4610,.height 6),(18521,.height 7),(9328,.vote 1 2),(37455,.vote 4 5),(13493,.both 1 2),(7710,.nested 4 5),(3855,.successor 5),(5028,.slope 6 7)],0x10000000e28633c310000000d31041a4100000014e4ae7ba10000000e6ca2f101000000109b3dd8210000000afe2e15e100000012513568e10000000bd929de4100000007f631580100000005ceb3b40100000012180b36410000000ad5788b810000000e6e33bae100000007f628304100000005ceb3b40100000003a7361001000000078a306b01000000033b3c76010000000562b0f24100000002277da4010000000562b0f24100000002277da4010000000227765101000000000000000,0xe32c8c00000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,15,55],⟨[0,1],[]⟩⟩,[(6168,.height 6),(11588,.height 7),(34240,.vote 1 2),(36416,.vote 4 5),(8878,.both 1 2),(2710,.slope 6 7)],0x10000000b36f473210000000a4b9f54810000000f0ed484810000000a9559c0010000000cd708f14100000008945a1bc10000000c8c5bc3c1000000086f038501000000076a589001000000061c1f0a010000000b87b0cec1000000076a5890010000000a397748c1000000061c1f0a01000000056e57bc0100000004342c7d0100000004f602120100000002fa013e0100000002fa013e0100000001fc00d40100000002fa013e0100000001fc00d401000000000000000,0x38884000000000000001800000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,15,63],⟨[0,1],[]⟩⟩,[(5867,.height 6),(12209,.height 7),(35276,.vote 1 2),(34439,.vote 4 5),(9038,.both 1 2),(3171,.slope 6 7)],0x10000000b6ab209210000000a7b1f2c810000000f544d5c810000000ac62dc0010000000d12462d4100000008bbef4fc10000000cc64077c10000000895ec7501000000082e0d26010000000624a819010000000cc4e2a021000000082e0d26010000000a54fc1bc10000000624a81901000000062f3f4781000000042a16b381000000050ce572010000000307bcde010000000307bcde0100000002052894010000000205289401000000000000000,0xc10800000000000030080000000000000002,6⟩,
  ⟨⟨[0,0,1,1,7,5,15,79],⟨[0,1],[]⟩⟩,[(18678,.height 7),(13733,.vote 1 2),(15527,.vote 4 5),(10077,.vote 5 6),(4628,.both 1 2),(5396,.successor 3),(7195,.nested 4 5),(15081,.both 5 6),(9684,.successor 6)],0x100000010686e76c10000000f7a92110100000012328dfe210000000e125601110000000f2ebcd4410000000c0fceb7410000000ec7caa4610000000d111be9a1000000080a7587f1000000070934cbe10000000b294dde91000000080a6b39d10000000768c2b54100000006b36952d100000004053571510000000303ee10a10000000a0d4043b10000000506a26bc10000000506958a210000000202a40c010000000607f5c3c10000000202aab0a10000000202a06281000000000000000,0x9040000,4⟩,
  ⟨⟨[0,0,1,1,7,5,15,95],⟨[0,1],[]⟩⟩,[(16520,.height 7),(37169,.vote 4 5),(25449,.vote 5 6),(4525,.both 1 2),(2429,.successor 3),(9050,.wait 5 6 5),(4858,.successor 6)],0x10000000f971b13d10000000e8eef8b6100000010c55ad0e10000000d78faac010000000f1c814c710000000c5dbefe610000000e942a43e10000000c5dc43b01000000090c22848100000007f0ec138100000007ffd724c100000005cb51010100000005d3b30fa100000004b882a981000000049f4a5d01000000038413ec010000000971014bc1000000060627afe100000003e8f51e01000000029b4e140100000002366b4581000000000000000,0x900000000000,5⟩,
  ⟨⟨[0,0,1,1,7,5,15,111],⟨[0,1],[]⟩⟩,[(31589,.height 7),(524,.vote 1 2),(31786,.vote 4 5),(9025,.both 1 2),(18051,.nested 4 5),(9025,.successor 5)],0x1000000194a78051100000016d7e2c6e10000001de759f56100000016b1e4c3810000001aef9a8171000000145256c4610000001b61cdf2e1000000142c58c1010000000c9bb863010000000a162c60810000001b61f63b61000000142c79b681000000180534d6a100000010cfb851c10000000a163eb0010000000790af040100000011a6ccbe810000000790a05e010000000c9bc9c821000000050b1f5801000000050b1bae81000000000000000,0x21000000,4⟩,
  ⟨⟨[0,0,1,1,7,5,15,127],⟨[0,1],[]⟩⟩,[(24316,.height 7),(75684,.vote 4 5)],0x100000018752d540100000015bd7da00100000015bd7da0010000001305cdec0100000015bd7da0010000001305cdec010000001305cdec01000000104e1e38010000000d966e84010000000adebed001000000104e1e38010000000d966e84010000000d966e84010000000adebed0010000000adebed00100000008270f1c010000000d966e840100000008270f1c0100000008270f1c01000000056f5f6801000000000000000,0x8000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,0,1,1,7,5,23,2],⟨[0,1],[]⟩⟩,[(7791,.height 7),(34675,.vote 1 2),(3506,.vote 3 4),(14394,.vote 4 5),(10277,.vote 5 6),(17950,.vote 6 7),(2535,.both 3 4),(1267,.successor 4),(2535,.both 5 6),(5070,.nested 6 7)],0x10000000913f2ed3100000008161d2861000000079a62092100000007bc0fd2710000000731df240100000006051ef40100000005c741646100000005796487e1000000052b96516100000003a64b362100000003a637d6c10000000441e65651000000026ece5161000000026ecd0491000000030a90f53100000001d3233e6100000002bcb0f721000000018543e6b1000000018543e6b1000000009bb26601000000056dc4893100000004bdc7f76100000004ddb8fb0100000003487c2901000000030a9aefe1000000030aa5ec6100000001d33404210000000220f5f15100000000e98f0591000000018552f631000000009bbe7261000000018549ce71000000009bb71f61000000009bb71f61000000000000000,0x160000400000001000000000058000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,23,3],⟨[0,1],[]⟩⟩,[(7787,.height 7),(32646,.vote 1 2),(3324,.vote 3 4),(17604,.vote 4 5),(11656,.vote 5 6),(15582,.vote 6 7),(2534,.both 3 4),(1267,.successor 4),(2534,.both 5 6),(5067,.nested 6 7)],0x100000008ca2c3ee10000000814f4a30100000007994d558100000007b344f9710000000730d154c100000006043d16c100000005c669700100000005789d0e41000000052ad4560100000003a5bcd24100000003a5ae30010000000441593d61000000026e71b041000000026e790161000000030a24fb0100000001d2dc964100000002bc6bd14100000001851def3100000001851def31000000009ba3c00100000004bcf0030100000004dcf1f0010000000347dc36c1000000030a0e0e41000000030a17360100000001d2d1924100000002209c1d6100000000e95fa16100000001850b9b01000000009b9516410000000185227e61000000009ba765c1000000009ba765c1000000000000000,0x1600008000000000100000000002c000080000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,23,5],⟨[0,1],[]⟩⟩,[(14602,.height 7),(41093,.vote 1 2),(5851,.vote 3 4),(11946,.vote 6 7),(5128,.both 1 2),(4751,.both 3 4),(2376,.successor 4),(4751,.both 5 6),(9502,.nested 6 7)],0x100000009e8438f9100000008edfc13410000000d78cc27e10000000ad47370110000000905246fe100000006a65473e100000009642d8c61000000073845e2c1000000088cb0d53100000005b31d45310000000a2e7a03e100000007fada61d100000006523ab261000000048f54261100000005b31d4531000000036b74ad6100000005213e5d2100000002d993367100000002d99336710000000123d3080100000008579683e100000006452750110000000566caf06100000003cccccac1000000052137bd3100000002d98db131000000059f2de3e100000003fd77c5d100000002e6c19a6100000001b5c4921100000002d98db1310000000123ce9d6100000002d996d8f10000000123d5f0610000000123d5f061000000000000000,0x6030020000c2040800,6⟩,
  ⟨⟨[0,0,1,1,7,5,23,7],⟨[0,1],[]⟩⟩,[(8488,.height 7),(32404,.vote 1 2),(4045,.vote 3 4),(19191,.vote 4 5),(11414,.vote 5 6),(12031,.vote 6 7),(2762,.both 3 4),(1381,.successor 4),(2762,.both 5 6),(5523,.nested 6 7)],0x1000000091e3efd61000000083135e3810000000848715c010000000876d59b1100000007878d2b41000000063fe83741000000064b85f38100000005f6b722c100000005a1ebfb8100000003f9cf63c100000003f9c44d0100000004a36ee72100000002a6819cc100000002a6872821000000035034744100000001fce7a4c100000002fb7715c100000001a825abd100000001a825abd100000000a9a89e01000000054cfc8401000000035014aac100000003501dd28100000001fcd589c10000000251a0be2100000000fe619d2100000001a80ee94100000000a99668c100000001a825cca100000000a9a8b84100000000a9a8b841000000000000000,0x304401800080020000000c010300100000,6⟩,
  ⟨⟨[0,0,1,1,7,5,23,9],⟨[0,1],[2]⟩⟩,[(23940,.vote 1 2),(7531,.vote 3 4),(25143,.vote 4 5),(14390,.vote 5 6),(13174,.vote 6 7),(1957,.both 1 2),(247,.successor 4),(2266,.both 5 6),(4452,.both 6 7),(6901,.late 2 8)],0x1000000073b1e315100000006b1c8c46100000007a413f1e100000006d5fa704100000006d2a43c21000000058ea7de41000000060e11b9a100000005336fb20100000003956d7201000000037e2ba9410000000405aaf15100000003754fc4a100000002f2ff9721000000025df618a100000001f2e6070100000001c8eaf3c100000001de2e2d6100000001748f7b7100000000db8fae41000000009edb50810000000368ee016100000002c3ccf401000000034336cf6100000002b802700100000001a199b7c100000001166da5a100000000d0d1cf61000000008b3452c1000000008b311241000000000000000,0x102183086466000001000410800c88000008000001900000000100000001c200000000001f11d90004000001c0000000003c2000000002,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,0,1,1,7,5,23,9],⟨[0,1,2],[]⟩⟩,[(495,.height 5),(495,.height 6),(4624,.height 7),(28974,.vote 1 2),(9626,.vote 3 4),(19339,.vote 4 5),(14613,.vote 5 6),(21835,.vote 6 7)],0x10000000691d2e0010000000691d2e00100000005f134b6010000000691d2e0010000000550968c010000000550968c0100000004aff8620100000003f3073e01000000036ebc0e010000000477526e0100000003e4ddc101000000035269140100000002bff4670100000002b1caea01000000022d7fba0100000001d3b1010100000001413c5401000000018ce19001000000010896600100000000e297d00100000000a9f1dc0100000000a9f1dc01000000008d9ee2010000000054f8ee010000000038a5f401000000002a7c7701000000001c52fa01000000001c52fa01000000000000000,0x373fdff7feffeffeffefefa01ec440181dfcffdffbfd38b18c1c6003fe00300000002001be7bf9fbfcfeff3fbfcffde7ff05200c0efcff472820100c00df3feffcf61100606ce18000100338c0000000006,26⟩,
  ⟨⟨[0,0,1,1,7,5,23,11],⟨[0,1],[2]⟩⟩,[(27114,.vote 1 2),(5552,.vote 3 4),(25839,.vote 4 5),(14446,.vote 5 6),(10377,.vote 6 7),(297,.successor 4),(2728,.both 5 6),(5359,.both 6 7),(8288,.late 2 8)],0x100000009948ed12100000008a76fb12100000008045f479100000008171519d100000008835c9bf10000000728841ff1000000069e0daa91000000063e5bf241000000044c903df100000004311c28e100000003a152cc710000000425ce76a100000002e293407100000002d6aa90a10000000255d47f910000000223d69821000000023da550c100000001bf2273b10000000106aad23100000000be23186100000003d0e632410000000345cf90c100000001f6b2dfc100000000fb52d3b100000000a790676100000000a7921101000000000000000,0x3c5b20000000602000000020000010000000e10000000007c3000040200,6⟩,
  ⟨⟨[0,0,1,1,7,5,23,11],⟨[0,1,2],[3]⟩⟩,[(38085,.vote 1 2),(7696,.vote 3 4),(15739,.vote 4 5),(9055,.vote 5 6),(11829,.vote 6 7),(314,.successor 4),(2879,.both 5 6),(5656,.both 6 7),(8747,.late 3 8)],0x100000009569f44810000000875fbbb5100000008a96d0fe100000008fc01deb1000000078df3f1d100000006fbd21a110000000696d7dd8100000004897043a1000000046c79142100000003d4cb53710000000460a8ef31000000030b7a409100000002feec4b310000000276e4fde10000000242243761000000025d62d09100000001d7e09531000000011532468100000000c8a7e90100000004070059510000000374383981000000021281592100000001094884b100000000b0d4656100000000b0d88e61000000000000000,0x780010018008000e000000,5⟩,
  ⟨⟨[0,0,1,1,7,5,23,11],⟨[0,1,2,3],[]⟩⟩,[(2727,.height 5),(2727,.height 6),(2727,.height 7),(73334,.vote 1 2),(2725,.vote 3 4),(5154,.vote 5 6),(10606,.vote 6 7)],0x100000005a35f2c81000000050754e2810000000702765301000000052e57750100000004e0525001000000044448060100000003f642e10100000003a83dbc010000000409ae3141000000038e1eb901000000030c3372010000000270292801000000022224030100000001d41ede010000000208224c01000000018619b90100000000ea0f6f01000000009c0a4a0100000002be2e4d01000000022224030100000001d41ede0100000000ea0f6f01000000009c0a4a01000000009c0a4a01000000000000000,0x4324598b26fbda2010c933c00e48000018060,11⟩,
  ⟨⟨[0,0,1,1,7,5,23,13],⟨[0,1],[2]⟩⟩,[(35214,.vote 1 2),(11013,.vote 3 4),(17742,.vote 4 5),(10294,.vote 5 6),(10826,.vote 6 7),(2443,.both 1 2),(110,.successor 4),(3006,.both 5 6),(6123,.late 2 7),(3227,.late 2 8)],0x100000009547265710000000893f9286100000009bcefc22100000008a7e711c1000000089a50c60100000006fe7a1e810000000792fa0701000000067df4690100000004b0550141000000045401c041000000050ca3ce610000000453edf061000000039b53b80100000002e2a0ec610000000286548fc1000000022a014ec100000002677f102100000001cd9f30710000000114f9c30100000000b8a6820100000004540cbe01000000039b5a6101000000022a0e3a410000000171603201000000011500a76100000000b8b44ac100000000b8a5a4c1000000000000000,0x100040300008180080100000004001001000100002,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,0,1,1,7,5,23,13],⟨[0,1,2],[]⟩⟩,[(895,.height 5),(895,.height 6),(4099,.height 7),(31533,.vote 1 2),(9720,.vote 3 4),(20547,.vote 4 5),(14264,.vote 5 6),(18046,.vote 6 7)],0x100000006a3b4830100000006a3b4830100000005fb38300100000006a3b483010000000552bbdd010000000552bbdd0100000004aa3f8a0100000003ce8cdd01000000035946e4010000000443d2d60100000003b4f1b0010000000326108a0100000002972f6401000000027d94370100000002084e3e0100000001dfd9cc010000000150f8a601000000015fd1eb0100000000ea8bf2010000000133461c0100000001000fc2010000000099a30e0100000000666cb401000000004cd187010000000033365a010000000033365a01000000000000000,0x1ca00200e2c0c0400000398801801c6230060108001ca01803001000200000006,8⟩,
  ⟨⟨[0,0,1,1,7,5,23,15],⟨[0,1],[2]⟩⟩,[(31676,.vote 1 2),(4949,.vote 3 4),(28381,.vote 4 5),(14735,.vote 5 6),(6892,.vote 6 7),(118,.successor 4),(3223,.both 5 6),(6564,.late 2 7),(3460,.late 2 8)],0x10000000adc587c8100000009bd8e848100000009199bbd9100000008f31b248100000009ade4dcd1000000080a65f3d1000000077ddf003100000006f5c347810000000506de8c2100000004a3e0c021000000042810a5b100000004a3c776b1000000033cfda6b10000000317deecb100000002b4eef9610000000251f12d610000000293eee81100000001eef2fab10000000128f9640100000000c5fb980100000003ddd4e7810000000251edf8210000000128e9f0b100000000c5f9fd6100000000c5f9fd61000000000000000,0x4e14100001100000800000800000800000003911000000000000002,6⟩,
  ⟨⟨[0,0,1,1,7,5,23,15],⟨[0,1,2],[3]⟩⟩,[(57133,.vote 1 2),(12983,.vote 3 4),(1105,.vote 5 6),(9900,.vote 6 7),(280,.successor 4),(3574,.both 5 6),(4058,.both 6 7),(3073,.late 3 7),(7894,.late 3 8)],0x1000000087ad22ee10000000643442a210000000742099fe100000008add5bcc100000006e2e01c61000000058d27bc0100000005c12ab86100000004ef61875100000004a3c3ffd100000004b19e3c41000000054fd2bfa100000003b32a1fe10000000398c549a10000000308e30f2100000002b4bcfc8100000002e7188d21000000023a207d810000000151c7a72100000000ec907e4100000002fb793da100000002545ac43100000001495c0e0100000000db9c000100000000db897fc1000000000000000,0x208102081040800002,6⟩,
  ⟨⟨[0,0,1,1,7,5,23,15],⟨[0,1,2,3],[]⟩⟩,[(3617,.height 5),(3617,.height 6),(3617,.height 7),(74450,.vote 1 2),(4654,.vote 5 6),(2235,.vote 6 7),(7808,.both 1 2)],0x10000000911088e41000000060b6c230100000007793b8f0100000004caa83d010000000875a744010000000532259401000000053a0b100100000004caa9e1010000000651ee410100000003a3594b0100000005e05b8c010000000331c6960100000002d461e501000000026554f08100000002b1e3540100000002056a7f01000000013673190100000000cef7660100000002d461e501000000026ce63201000000013673190100000000cef7660100000000cef76601000000000000000,0x1200000c0,7⟩,
  ⟨⟨[0,0,1,1,7,5,23,23],⟨[0,1],[2]⟩⟩,[(50353,.vote 1 2),(9921,.vote 3 4),(8204,.vote 5 6),(22710,.vote 6 7),(61,.wait 3 4 3),(63,.both 5 6),(100,.nested 6 7),(8588,.late 2 8)],0x100000009896eb3310000000893e437910000000746f76751000000079ed4ec9100000008fa42e621000000079659f4a1000000069112f99100000006a28641d100000005cbd40a2100000005bc8e8f21000000069105a9f100000006a6e20af1000000052ce633b100000004bec04c3100000003daa404a100000003cf2fe86100000001f6fc0d8100000001ed6d4cc100000001ed52ad8100000001e5aff0010000000013242551000000000b7ebf21000000000989c0e10000000003d0086100000000099c10610000000003deae610000000003d15ec1000000000000000,0x20100882001010400002c08106003600000,17⟩,
  ⟨⟨[0,0,1,1,7,5,23,23],⟨[0,1,2],[3]⟩⟩,[(1253,.height 5),(59788,.vote 1 2),(5464,.vote 6 7),(4378,.both 1 2),(724,.successor 2),(4672,.wait 3 4 3),(1514,.successor 4),(3593,.both 5 6),(6752,.nested 6 7),(11862,.late 3 8)],0x100000007bef7eb210000000831fe1911000000079fdf521100000006f125cb2100000005761dfee100000005f387faf1000000056163bdf1000000080f25a0e10000000549c6da11000000061cf79e51000000058ad3615100000003d42570510000000341f647510000000549c9904100000003169eb6a10000000523cfd4f100000002daff5ac100000002db02110100000001246584010000000523e7aee100000002db133b1100000002db15f1410000000124756aa100000002db03a1c1000000012466c4a1000000012468f001000000000000000,0x820002800002,7⟩,
  ⟨⟨[0,0,1,1,7,5,23,23],⟨[0,1,2,3],[]⟩⟩,[(3125,.height 5),(5625,.height 7),(73979,.vote 1 2),(2739,.vote 2 3),(3473,.vote 5 6),(4966,.vote 6 7),(407,.both 1 2),(2556,.both 3 4),(249,.successor 4),(2500,.nested 6 7),(381,.slope 3 4)],0x10000000535f4751100000004dc8b7aa1000000054b36376100000003fb2a72a100000003d056cd810000000376ee2e0100000005bcc422c100000004014e070100000003d054d701000000036e049901000000026ab7522100000002114f6881000000036c400e61000000020a31a4010000000324a6b54100000001bf08eb0100000001bf0676e100000000b2d05e01000000037e0f61e10000000218711a0100000001bf0676e100000000b2d05e0100000001bf0676e100000000b2d05e0100000000b2ce6781000000000000000,0x70000280,7⟩,
  ⟨⟨[0,0,1,1,7,5,23,31],⟨[0,1],[2]⟩⟩,[(54478,.vote 1 2),(12665,.vote 3 4),(4622,.vote 5 6),(15511,.vote 6 7),(1882,.both 5 6),(3764,.late 2 7),(7077,.late 2 8)],0x10000000a9c028ea10000000965d8b3a1000000078b0b3a01000000082b5379f100000009b316c46100000007ed6706c100000006c124e0a100000006bb324ee100000006a6365ea100000005dbbcdfa1000000064d8a3e61000000069a80822100000004f38adcc10000000499dd28210000000467fa1d41000000039d809e4100000003806f12a1000000027c284281000000025f6c7d010000000194f2fe01000000015acfe6c100000000739aa24100000000739aa241000000000000000,0x8082041000818000001010000080002,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,0,1,1,7,5,23,31],⟨[0,1,2],[3]⟩⟩,[(60932,.vote 1 2),(12150,.vote 3 4),(945,.vote 5 6),(5435,.vote 6 7),(3851,.both 5 6),(5237,.both 6 7),(2080,.late 3 7),(9371,.late 3 8)],0x100000008b18bae71000000068268ecb1000000076103c081000000090fb4215100000007307d3a7100000005c5d7b3d100000005f0f8b56100000005489723e100000004fe5dc22100000004d94a59f1000000055fe3003100000003d66e951100000003ad02e0310000000346ef021100000002f1b2644100000003232f8391000000026ae89381000000016dd632110000000102931c210000000277edfbd100000000ec8c2c0100000000ec8d59e1000000000000000,0x200800002,6⟩,
  ⟨⟨[0,0,1,1,7,5,23,31],⟨[0,1,2,3],[]⟩⟩,[(3529,.height 5),(3529,.height 6),(3529,.height 7),(76401,.vote 1 2),(4044,.vote 5 6),(1348,.vote 6 7),(7619,.both 1 2)],0x100000008cdf88b3100000005d78fc5010000000793420aa100000004f560e2e10000000852b07c91000000055a66c10100000005042b8f0100000004655ad201000000062aa05de1000000038cb08301000000059a8b99e100000002fc9bbf0100000002c2c22d010000000232ad690100000002a11a740100000001f8d3d701000000012ee5810100000000c9ee5601000000025dcb020100000000c9ee560100000000c9ee5601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,5,23,37],⟨[0,1],[]⟩⟩,[(5781,.height 6),(10455,.height 7),(46564,.vote 1 2),(4587,.vote 3 4),(14761,.vote 4 5),(3091,.both 1 2),(6449,.both 3 4),(4780,.nested 4 5),(2390,.successor 5),(1142,.slope 6 7)],0x10000000b72ef1af10000000a0ee9eb310000000e0e8e93510000000b996884010000000940a50a7100000006f6a0deb100000009258028b100000006f69e1ea10000000882c1420100000004f200ae010000000a3c52d70100000007df640611000000069ea1c08100000004bb8c469100000006a4ef7c71000000038ca930010000000528752471000000025234b30100000003de57dc01000000018c232201000000075f040421000000056a7b07e100000003bb0531b1000000025234b8a100000003de57dc01000000018c232201000000018c2327a1000000000000000,0x380300010000302301000,7⟩,
  ⟨⟨[0,0,1,1,7,5,23,39],⟨[0,1],[]⟩⟩,[(3182,.height 6),(11893,.height 7),(44224,.vote 1 2),(3726,.vote 3 4),(18214,.vote 4 5),(2870,.both 1 2),(5988,.both 3 4),(4438,.nested 4 5),(2219,.successor 5),(3246,.slope 6 7)],0x10000000aa155e5a10000000956c655c10000000cf0bf1ba10000000aa693e08100000008973f7b010000000677251981000000087e0c74810000000677231b810000000749262dc100000003eee88e0100000008b148ca61000000061694f5e1000000053ddea2010000000336f54901000000055ebadf21000000027f18660100000004ca0dc7c10000000227b83c0100000003978a8d21000000016fd0280100000005074f15810000000227b2a38100000003978a8d21000000016fd02801000000016fd1e281000000000000000,0x60080000000180201000,6⟩,
  ⟨⟨[0,0,1,1,7,5,23,45],⟨[0,1],[]⟩⟩,[(14300,.height 7),(26454,.vote 1 2),(11092,.vote 3 4),(33853,.vote 4 5),(7150,.both 1 2),(7150,.slope 6 7)],0x1000000082abcd221000000076d35b7810000000c07ef8fe100000008ca31ce010000000924682a4100000005b60344c100000008e843ecc10000000597f1260100000003fed0d2010000000265b07e010000000719fc9a21000000033240a80100000004f0f7a27100000001992054010000000265b07e0100000000cc902a01000000033240a8010000000265b07e010000000265b07e01000000019920540100000004e9731ac10000000265b07e010000000199205401000000000000000,0x69800000000000000000000000000000002,6⟩,
  ⟨⟨[0,0,1,1,7,5,23,47],⟨[0,1],[]⟩⟩,[(13695,.height 7),(28141,.vote 1 2),(10648,.vote 3 4),(33820,.vote 4 5),(6848,.both 1 2),(6848,.slope 6 7)],0x100000007d22c0901000000071cad98010000000b8658cf01000000086af37b0100000008c1531001000000057816c6010000000887c7c601000000055b51210100000003d37ff401000000024baec70100000006a53b0a01000000030f9b070100000004b4407f010000000187c9da01000000024baec70100000000c3dd9a01000000030f93b401000000024baec701000000024baec7010000000187c9da01000000024bc4c0010000000187d88001000000000000000,0x6980000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,23,55],⟨[0,1],[]⟩⟩,[(1270,.height 6),(11613,.height 7),(41447,.vote 1 2),(2012,.vote 3 4),(32598,.vote 4 5),(5889,.wait 3 4 3),(5172,.slope 6 7)],0x100000009985ef7e1000000083796dec1000000083796dec1000000076f7d48c100000006c70299010000000536cf6d010000000536cf6d01000000046eb5d701000000063a89e3a100000002de82ab0100000005566b0cc1000000048e5176c10000000255a39b01000000018d8a0501000000044f185cb1000000016decc20100000004cc8e7ba10000000228d5e10100000003996b92b100000001708e960100000003997de23100000001709d3c0100000001709445c1000000000000000,0x7001800400000000010804008000,6⟩,
  ⟨⟨[0,0,1,1,7,5,23,63],⟨[0,1],[]⟩⟩,[(1749,.height 6),(10869,.height 7),(36597,.vote 1 2),(15140,.vote 3 4),(30663,.vote 4 5),(422,.both 1 2),(4560,.slope 6 7)],0x10000000b540528a100000009f7fa29810000000a451fbb3100000008bbb7c0010000000a11e62741000000073c5777c1000000076ca2bfc100000005e9b5c4010000000480b4c6010000000317b3c80100000007731dbf3100000005e9b5c401000000049aa0c3c10000000317b3c8010000000317b3c80100000001aeb2ca0100000002d201fc01000000021d817d01000000021d817d01000000016900fe01000000016900fe01000000000000000,0x18000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,23,87],⟨[0,1],[]⟩⟩,[(10499,.height 7),(37640,.vote 1 2),(2638,.vote 3 4),(18515,.vote 4 5),(18354,.vote 5 6),(2085,.both 1 2),(77,.successor 2),(4169,.both 3 4),(1931,.successor 4),(4092,.wait 5 6 5)],0x1000000090c3aa551000000082adb59b100000009f0b3398100000008d8d6039100000007aad83f31000000062ab208f1000000072674a9f10000000628839ba1000000062ceb4a81000000042cb9b201000000052cd5233100000004acb1f8e1000000032c9d2c7100000002ac861ba1000000042cb3b7a1000000022c7f610100000006856dae71000000042f1551c1000000042f0dd8c10000000258c1f20100000002803e4d8100000001001be901000000010015eea1000000000000000,0x2802400000000000002,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,0,1,1,7,5,23,95],⟨[0,1],[]⟩⟩,[(9410,.height 7),(36050,.vote 1 2),(13595,.vote 3 4),(15828,.vote 4 5),(12319,.vote 5 6),(1828,.both 1 2),(1963,.successor 4),(5485,.both 5 6),(3522,.successor 6)],0x10000000a342c99b1000000095f1870f10000000b2fa0c73100000009dec881a100000009cf61eb7100000007a58fda71000000088dd40591000000073cf2588100000005438e1021000000049b1c2f61000000049b19f29100000003f2b7c191000000034a395a1100000002a1cdc19100000002a1c463e100000001f952832100000004630f3db1000000034a4bb36100000001f95f00010000000150ea00010000000150ec2921000000000000000,0x200000080400000002,6⟩,
  ⟨⟨[0,0,1,1,7,5,23,119],⟨[0,1],[]⟩⟩,[(13375,.height 7),(49918,.vote 1 2),(11463,.vote 4 5),(3442,.successor 2),(8032,.wait 3 4 3),(9180,.nested 4 5),(4590,.successor 5)],0x10000000bd36e79010000000acccd16010000000acce38f010000000953d6a68100000008d618ae0100000006df6a280100000006df78ce0100000005e41a380100000007dabffa0100000003ed5d0c010000000ac29daa0100000008f73d18810000000610382a0100000004b25f9e01000000068ba3e70100000002f205c901000000068ba3e70100000002f205c90100000004e8bba98100000001f6ae860100000001f6b46801000000000000000,0x4000000040200,6⟩,
  ⟨⟨[0,0,1,1,7,5,23,127],⟨[0,1],[]⟩⟩,[(13545,.height 7),(51069,.vote 1 2),(16793,.vote 3 4),(18593,.vote 4 5)],0x10000000f23416e010000000d9fbae3010000000d9fbae3010000000c1c3458010000000d9fbae3010000000a98adcd010000000a98adcd0100000009152742010000000791a0b701000000060e1a2c010000000a98adcd0100000009152742010000000791a0b701000000060e1a2c01000000060e1a2c01000000048a93a101000000060e1a2c01000000048a93a101000000048a93a10100000003070d1601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,5,31,2],⟨[0,1],[]⟩⟩,[(8122,.height 7),(31092,.vote 1 2),(19707,.vote 4 5),(12310,.vote 5 6),(20922,.vote 6 7),(2933,.wait 5 6 5),(4914,.nested 6 7)],0x1000000093b1d5ea1000000082f98432100000007f90aaae1000000072bf229010000000948bbb2a10000000777fd16a100000007416f7e61000000067456fc81000000050529ef41000000044d8ec2c100000003fb952f010000000395fce201000000034fb1470100000002de61b58100000002de61b5810000000226c6890100000001caea94f100000000b790300100000005498456a10000000499c7532100000003f1e95101000000043df43ea10000000396163c810000000282b147410000000226de32c1000000016f4c52010000000113793d810000000113793d8100000000b7a6290100000000b791e0c1000000000000000,0x6000000000010000000002000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,31,3],⟨[0,1],[]⟩⟩,[(8067,.height 7),(31507,.vote 1 2),(21840,.vote 4 5),(12221,.vote 5 6),(18571,.vote 6 7),(2914,.wait 5 6 5),(4880,.nested 6 7)],0x100000008e53b3041000000082156434100000007eb2b12c1000000071f743201000000093899f641000000076b0104410000000734d5d3c100000006691ef30100000004fc684081000000044613018100000003f4953101000000038fb18e010000000349e2760100000002d95c4f0100000002d95c4f01000000022307100100000001c7ed86e100000000b65c9201000000049187694100000003ead3a1010000000436607341000000038facab01000000027e2441810000000222fd4b81000000016c9bd801000000011174e201000000011174e20100000000b64dec0100000000b6617381000000000000000,0x3800000000003000000000300000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,31,5],⟨[0,1],[]⟩⟩,[(15979,.height 7),(48074,.vote 1 2),(19179,.vote 6 7),(1331,.both 1 2),(5771,.wait 5 6 5),(9666,.nested 6 7)],0x10000000d843598c10000000be3ecf5310000000cf8ee33f10000000ac220b8910000000dbb16dee10000000a1d916b210000000b1e1b16c100000008ef977b6100000008ef977b61000000070e02025100000008d6910a31000000070dfdfc01000000075fc016e100000005a4cd628100000005a4cd6281000000043b9cc901000000038708829100000001693b9601000000070a59d45100000005a4a27641000000062dca89c100000004b3e4b96100000004b3e4b9610000000386ed0b5100000003e6407d3100000002d24b3a0100000003240d54e1000000021db86b81000000021db86b810000000169259d010000000169319f41000000000000000,0x18000100180000000,5⟩,
  ⟨⟨[0,0,1,1,7,5,31,7],⟨[0,1],[]⟩⟩,[(7688,.height 7),(27528,.vote 1 2),(3533,.vote 3 4),(25547,.vote 4 5),(14202,.vote 5 6),(14075,.vote 6 7),(2777,.wait 5 6 5),(4651,.nested 6 7)],0x100000009076473a1000000082b6fdba1000000083cd3770100000007b85040a100000008872a9be100000006cf416be100000006de2915a1000000061c04e50100000004c0710c010000000412ab92c1000000042a17ec0100000003fc7be581000000032254ba8100000002b717b9c100000002b717b9c1000000020952408100000001b27b193100000000adc74e0100000004aa4f61a10000000364e7ad010000000260377b01000000020955a8c100000001b2691b410000000104a576c10000000104a576c100000000adc3a48100000000adce5fc1000000000000000,0x1c222020200000003000000000018800000000800001000002,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,0,1,1,7,5,31,9],⟨[0,1],[]⟩⟩,[(6846,.height 7),(21794,.vote 1 2),(45269,.vote 2 3),(1795,.vote 4 5),(966,.vote 5 6),(22329,.vote 6 7),(374,.wait 5 6 5),(627,.nested 6 7)],0x10000000749241241000000068546784100000005c6e5e1c100000004ffc94d610000000699b0f1010000000508fd9881000000050aff7b010000000441a4dd810000000438acb90100000003784a4001000000050aa67e81000000044f3e1d61000000045a744b01000000039ccde0c10000000393d5bc4100000002df2776810000000192ab6f010000000163daa20100000000b76b8501000000008a92ce81000000008c94b101000000007527648100000000464ccb81000000002ee4650100000000232b4bc100000000177232810000000017686681000000000000000,0x3c0005e33823c00de05e0584c0b8013021020780138138040807801bc2e0a780dc0c3800e001806003801300c0001802,9⟩,
  ⟨⟨[0,0,1,1,7,5,31,11],⟨[0,1],[2]⟩⟩,[(47783,.vote 1 2),(399,.vote 5 6),(15962,.vote 6 7),(4791,.both 1 2),(5706,.wait 5 6 5),(9558,.nested 6 7),(15800,.late 2 8)],0x10000000bdd38e4310000000aac53b4e10000000b9133432100000009e74a7d510000000c99fd00a100000009dc790ee10000000a4bdf658100000008e15fa7c10000000841db7941000000070ae1e4a100000007b710c141000000064ee208c100000006a47da9610000000594a33381000000050be8c281000000042f7b5101000000037cdea2e100000001652b8c0100000004fa60a4e100000004b1dd03c1000000038df506a10000000217b6558100000001652439010000000165202981000000000000000,0x80004000010020000,5⟩,
  ⟨⟨[0,0,1,1,7,5,31,11],⟨[0,1,2],[3]⟩⟩,[(48625,.vote 1 2),(1049,.vote 5 6),(14972,.vote 6 7),(5850,.both 1 2),(5420,.wait 5 6 5),(9078,.nested 6 7),(15007,.late 3 8)],0x100000009de458e810000000b7d86390100000009759981c10000000bd14a3a21000000092c0da0410000000a2fc1de11000000088273430100000007eaf1dc8100000006cd2b100100000007b104ffb100000005fdcd32c1000000069eeec0a1000000054ce9628100000004cb0cc18100000003f9b1c90100000003501b67c100000001534296010000000488a493410000000488ab8101000000037d04990100000001fcc2eb8100000001532c9d01000000015339bd01000000000000000,0x80000008000,5⟩,
  ⟨⟨[0,0,1,1,7,5,31,11],⟨[0,1,2,3],[]⟩⟩,[(3613,.height 5),(6503,.height 7),(67673,.vote 1 2),(4401,.vote 5 6),(11021,.vote 6 7),(3899,.both 1 2),(2890,.nested 6 7)],0x10000000831e863910000000618cb994100000008663976a100000006029612e10000000765ab65d1000000059b32e381000000055468548100000004c685b2c100000005aade34b100000003d5f4014100000004cfca08e1000000033ae83b81000000031190bc81000000026c2f17010000000204d8030100000000cebcce0100000002d38749e100000002d3828181000000026c27c401000000013610388100000000ceb57b0100000000cebcce01000000000000000,0x1333400000000,8⟩,
  ⟨⟨[0,0,1,1,7,5,31,13],⟨[0,1],[2]⟩⟩,[(41997,.vote 1 2),(15207,.vote 6 7),(10070,.both 1 2),(6012,.wait 5 6 5),(10070,.nested 6 7),(16645,.late 2 8)],0x10000000a9c53b3c100000009f563f2a10000000dd17b21910000000a65cc0f310000000bca5e086100000008bd15e7c10000000ccceaa651000000094ee31e0100000008a6d36f810000000759397c8100000009a07f235100000006a51d3ac100000008c3e2b6e100000005e0f0e4810000000550e373810000000468b3c10100000003aca0a3c10000000178397a0100000007a8217b5100000004e636b00100000003aca9cb81000000045b3648e10000000234613381000000017840cd010000000178470901000000000000000,0x100000040100000,5⟩,
  ⟨⟨[0,0,1,1,7,5,31,13],⟨[0,1,2],[]⟩⟩,[(7946,.height 7),(39688,.vote 1 2),(17849,.vote 4 5),(12119,.vote 5 6),(18075,.vote 6 7),(1616,.wait 5 6 5),(2708,.nested 6 7)],0x100000007dc17c50100000007e4c4310100000006fd17bd01000000093b23ef01000000077477730100000007a3e0dd0100000006a8d5ea01000000052dbed50100000004b2c0040100000004dbf90801000000041d2f7a81000000044d9bb801000000038522eb01000000035e65ed0100000002bcaa1e0100000001f5140401000000012bb88401000000025f228b0100000001f9f3da01000000012f96780100000000ca722c010000000097d5a10100000000653916010000000065244c01000000000000000,0x38100100000390c0901030038400204008006,7⟩,
  ⟨⟨[0,0,1,1,7,5,31,15],⟨[0,1],[2]⟩⟩,[(45033,.vote 1 2),(13443,.vote 6 7),(7808,.both 1 2),(6193,.wait 5 6 5),(10374,.nested 6 7),(17149,.late 2 8)],0x10000000bd8204fe10000000add4c10e10000000d77ab1e910000000ab677f4c10000000c984ff0e10000000988f714c10000000bd7dbb471000000099716842100000008e9f401a100000007923a95f1000000091a9e95f100000006d8c8c4c100000007d5e5b121000000060ea1ab81000000057a3af281000000048afa2b0100000003c917d4b10000000183ab2a01000000050c15062100000003c90eacf1000000024575c2810000000183a3d70100000001839b19c1000000000000000,0x400400000080000,5⟩,
  ⟨⟨[0,0,1,1,7,5,31,15],⟨[0,1,2],[3]⟩⟩,[(46341,.vote 1 2),(303,.vote 5 6),(9410,.vote 6 7),(10956,.both 1 2),(6060,.wait 5 6 5),(10151,.nested 6 7),(16779,.late 3 8)],0x100000009e08727010000000e2bd0ec110000000a81bdd2910000000bc771096100000008ad1979810000000c8212c501000000096abf20c100000008c155608100000007755fa56100000009d5e1333100000006b2db99e100000008763af0e100000005ed17dac1000000055be1c8410000000471d0848100000003b42c7241000000017b41d80100000004f8f998c100000003c13b09610000000238f33ec1000000017b4cd481000000017b481d01000000000000000,0x1000400,4⟩,
  ⟨⟨[0,0,1,1,7,5,31,15],⟨[0,1,2,3],[]⟩⟩,[(4257,.height 5),(7662,.height 7),(66307,.vote 1 2),(3692,.vote 5 6),(6407,.vote 6 7),(8270,.both 1 2),(3405,.nested 6 7)],0x10000000ac213da91000000072ef9e4a100000008e6101b4100000005f67d6bc100000009952baab100000006704565c1000000063771ab01000000056053c86100000007b4e570210000000484f72aa1000000068d23184100000003ce491d41000000039d93a1c100000002dab835810000000260f7ff0100000000f3966601000000035472edc100000002daad3901000000016d511e4100000000f38b698100000000f3966601000000000000000,0x40000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,0,1,1,7,5,31,23],⟨[0,1],[2]⟩⟩,[(53580,.vote 1 2),(5966,.vote 3 4),(7455,.vote 5 6),(23653,.vote 6 7),(48,.wait 5 6 5),(80,.nested 6 7),(9218,.late 2 8)],0x10000000a44e13001000000093d268a0100000007d9776e21000000083557c5010000000987ec38410000000806284b01000000071934c28100000006fe8e9f0100000006ffe46b01000000062998c801000000071633ae81000000072531ed0100000005972ee141000000051e852a01000000051faa22010000000418bc90010000000210e39401000000020ae16c01000000000a7160010000000008f4840100000000047694010000000002f9b8010000000003011401000000000000000,0x182020080608208080600830600c0000,6⟩,
  ⟨⟨[0,0,1,1,7,5,31,23],⟨[0,1,2],[3]⟩⟩,[(61387,.vote 1 2),(1101,.vote 3 4),(9407,.vote 6 7),(327,.both 1 2),(5103,.wait 5 6 5),(8547,.nested 6 7),(14128,.late 3 8)],0x10000000a6f3e8a41000000082e76be8100000009028c79210000000b1f172c6100000008cd186ba1000000073ef337410000000757eba66100000007e6905fa1000000063cc42e7100000005d577d49100000005d32035e100000004c03ad9a100000004831a2d4100000004fd5e39c100000003be072081000000031e6a6f51000000013f58ee0100000004288595a1000000031e65db7100000001deffe6c1000000013f554481000000013f629e41000000000000000,0x1000004000,5⟩,
  ⟨⟨[0,0,1,1,7,5,31,23],⟨[0,1,2,3],[]⟩⟩,[(3812,.height 5),(6862,.height 7),(70485,.vote 1 2),(3643,.vote 5 6),(4741,.vote 6 7),(7406,.both 1 2),(3050,.nested 6 7)],0x100000009a26b56b1000000066ee97f4100000007e4a7ef4100000005439705c10000000880dedfb1000000059ad4e50100000005cdbbe68100000004deff914100000006df9229e1000000040c24134100000005c827ca41000000033ce8ed8100000003688a5c81000000028e66db0100000002214f9c0100000000da1fd80100000002fb81c381000000028e6e2e0100000001473ac08100000000da272b0100000000da1fd801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,5,31,31],⟨[0,1],[2]⟩⟩,[(56734,.vote 1 2),(7436,.vote 5 6),(22109,.vote 6 7),(785,.both 5 6),(1256,.nested 6 7),(11680,.late 2 8)],0x10000000c14d69fa10000000ac6abbfa100000009607dca510000000968e037110000000b8f60776100000009a694336100000008767f1e71000000085a0fea31000000085a0fea31000000078ad51f1100000007a42eca71000000073def28d1000000068a65acd1000000060639cbd1000000060639cbd100000004d926d3a100000002b4e7b74100000002547750010000000090a89ae100000000303833a100000000303833a1000000000000000,0x2000008000400004004002,6⟩,
  ⟨⟨[0,0,1,1,7,5,31,31],⟨[0,1,2],[3]⟩⟩,[(65948,.vote 1 2),(1995,.vote 5 6),(10514,.vote 6 7),(3721,.both 5 6),(5954,.nested 6 7),(11867,.late 3 8)],0x1000000092635a6910000000739d90c4100000007c97b31d100000009f0be5b4100000008001eb0610000000672da5c3100000006b46d4fb100000006b46d4fb100000005deee20d1000000053d3ca2d10000000528fdc7d100000004729470b1000000043feeb1d1000000043feeb1d1000000038948d5a100000002c4a39fc1000000015258360100000002911199d100000000e49869a100000000e49116a1000000000000000,0x4008002002,5⟩,
  ⟨⟨[0,0,1,1,7,5,31,31],⟨[0,1,2,3],[]⟩⟩,[(3933,.height 5),(3933,.height 6),(3933,.height 7),(72376,.vote 1 2),(3665,.vote 5 6),(3670,.vote 6 7),(8490,.both 1 2)],0x10000000aad946ad10000000702a24501000000087431dcc10000000589a34241000000094d549bc100000005fa29310100000005fa2931010000000502866a8100000007a6b6eba100000004653d8601000000066ebf9a410000000384313801000000038431380100000002a324ea0100000002329ec30100000000e10c4e0100000002a324ea0100000000e10c4e0100000000e10c4e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,5,31,37],⟨[0,1],[]⟩⟩,[(6181,.height 6),(12066,.height 7),(34901,.vote 1 2),(34786,.vote 4 5),(9124,.both 1 2),(2943,.slope 6 7)],0x10000000bfec9b8010000000b0cf698410000000fcf2610410000000b373c9f010000000db460a881000000095387b9810000000d67b06981000000092d2f9a01000000078845b201000000063fd3aa010000000ac75f2ea1000000068342d90100000009a43ca391000000057e38ad01000000057e38ad010000000446a09c01000000030f088b01000000020a05b20100000007a70f4841000000041428b00100000006449c7a81000000030f1e8401000000030f1e8401000000020a145801000000000000000,0x388000180001c0000000,7⟩,
  ⟨⟨[0,0,1,1,7,5,31,39],⟨[0,1],[]⟩⟩,[(3151,.height 6),(13581,.height 7),(33946,.vote 1 2),(35741,.vote 4 5),(8366,.both 1 2),(5215,.slope 6 7)],0x10000000a3e8676610000000960c3b7c10000000d1e2d5fc1000000093d9461010000000c7531a3410000000871694dc10000000c2ed2f5c1000000084e39f70100000005802ab9010000000490d04f010000000871694dc10000000490d04f0100000007820ee3c100000003a175e50100000003a175e50100000002b21b7b0100000002ce0f3e0100000001deb4d40100000003bd69a80100000002ce0f3e0100000002ce0f3e0100000001deb4d401000000000000000,0x380000000000300000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,31,45],⟨[0,1],[]⟩⟩,[(1324,.height 6),(16125,.height 7),(29811,.vote 1 2),(36615,.vote 4 5),(8724,.both 1 2),(7401,.slope 6 7)],0x10000000a42c2d201000000095b7b67410000000d8ef2b4810000000983d8a9010000000be52aa08100000007b55879810000000b9bba69810000000790a05e01000000059d68130100000003aa2fc8010000000967a7aec100000004a3cf970100000006c4dd89a100000002b0974c0100000003aa2fc80100000001b6f77d0100000002ecc9740100000001f330f80100000005fe60fc8100000002ecdf6d0100000001f33f9e01000000000000000,0xc0400000000102000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,31,47],⟨[0,1],[]⟩⟩,[(1336,.height 6),(15280,.height 7),(30907,.vote 1 2),(37198,.vote 4 5),(8308,.both 1 2),(6972,.slope 6 7)],0x100000009d01def0100000008f3e4c5410000000cf4139881000000091a5c44010000000b5e9229810000000761e9f0810000000b18b06081000000073ef90c01000000056395d4010000000388329c0100000008cf3093a10000000475e438010000000674385481000000029a8100010000000388329c0100000001accf640100000002c914d40100000001db63380100000002c914d40100000001db633801000000000000000,0x3010000000000808000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,31,55],⟨[0,1],[]⟩⟩,[(1268,.height 6),(12011,.height 7),(39486,.vote 1 2),(41864,.vote 4 5),(5371,.slope 6 7)],0x1000000099ce8ad010000000820fe60010000000820fe600100000006a51413010000000a5ae17d0100000007630ce30100000007630ce30100000005e722960100000003ad3f790100000002ef4dfc01000000052929c60100000003ad3f7901000000046b38490100000002ef4dfc010000000231552c01000000017363af010000000239ea7001000000017bf1a0010000000239d47701000000017be2fa01000000000000000,0xe0408000000000000601000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,0,1,1,7,5,31,63],⟨[0,1],[]⟩⟩,[(1212,.height 6),(12750,.height 7),(41018,.vote 1 2),(39250,.vote 4 5),(5769,.slope 6 7)],0x10000000ad1d79701000000094262d901000000094262d90100000007b2ee1b010000000ad1d7970100000007b2ee1b0100000007b2ee1b010000000623795d010000000494049f0100000003048fe1010000000623795d010000000494049f010000000494049f0100000003048fe10100000003048fe10100000001751b230100000002572f1d01000000018f74be01000000018f74be01000000000000000,0xe0080000000003010000000000002,6⟩,
  ⟨⟨[0,0,1,1,7,5,31,95],⟨[0,1],[2]⟩⟩,[(58368,.vote 1 2),(3159,.vote 5 6),(9398,.both 1 2),(9398,.wait 5 6 5),(19677,.late 2 8)],0x10000000c9d8094210000000b8b2e29010000000e7454ec710000000b63ab9b810000000deb9c93a10000000a651884010000000d4e3f47710000000a3d95f6810000000a3d95f6810000000917805181000000093202ea3100000006cb4d3b0100000007de1f8ce100000005a537960100000005a5379601000000047f21f101000000085ea87da10000000465ed4e01000000024c331681000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,5,31,95],⟨[0,1,2],[]⟩⟩,[(5421,.height 7),(27465,.vote 1 2),(9911,.vote 3 4),(32194,.vote 4 5),(22756,.vote 5 6),(2254,.wait 5 6 5)],0x100000005a021e4c100000005b853fdc100000005172ee08100000005a021e4c10000000469f0b6c1000000047609c34100000003d4e4a60100000002ed36388100000002929a6b8100000002babf65010000000260239801000000020587cb0100000001aaebfe0100000001aaebfe010000000150503101000000023414c2210000000136312e01000000008d12a081000000000000000,0x1020000000000128208000200000002,7⟩,
  ⟨⟨[0,0,1,1,7,5,31,127],⟨[0,1],[]⟩⟩,[(14070,.height 7),(42243,.vote 1 2),(43687,.vote 4 5)],0x10000000e26e9d2010000000c945e10010000000c945e10010000000b01d24e010000000e26e9d2010000000b01d24e010000000b01d24e01000000096f468c0100000007dcbaca01000000064a2f0801000000096f468c0100000007dcbaca0100000007dcbaca01000000064a2f0801000000064a2f080100000004b7a3460100000004b7a346010000000325178401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,5,37],⟨[0,1],[]⟩⟩,[(31496,.height 6),(22088,.vote 4 5),(1658,.successor 2),(16577,.gap 3 5),(13262,.nested 4 5),(14919,.successor 5)],0x10000001787277d8100000014317b738100000018a3a9f68100000013ea4af6c10000000f7813e8410000000cc8652781000000101e09de810000000c98f1f0010000000c59bebd01000000058ec213010000001461134a0100000010ac7d27810000000c59dd418100000009436506c100000009435bdf0100000003b48b26010000000c59dd418100000009436506c1000000058edbb58100000003b492790100000003b48b2601000000000000000,0xc0000,5⟩,
  ⟨⟨[0,0,1,1,7,5,39],⟨[0,1],[]⟩⟩,[(31433,.height 6),(22244,.vote 4 5),(1654,.successor 2),(16544,.gap 3 5),(13235,.nested 4 5),(14889,.successor 5)],0x1000000177b0f2d41000000142713444100000018971a054100000013e023c8210000000f701edbe10000000cc1d26a410000001015d1fcc10000000c9285a6810000000c53736901000000058becfa0100000015b991fa6100000010a3ed61c10000000cf144b761000000093e9ecc21000000093ea3600100000003b2a7c001000000093e9ecc2100000003b2a4168100000003b2a7c001000000000000000,0x180000,5⟩,
  ⟨⟨[0,0,1,1,7,5,45],⟨[0,1],[]⟩⟩,[(35415,.height 6),(34229,.vote 4 5),(20237,.nested 4 5),(10119,.successor 5)],0x10000001cd625b64100000018e0ea81410000001c456c26c1000000169df01f010000001adb890621000000160d2d67c10000001971af0d4100000013ca3305810000000b4ef80f81000000087b3af60100000018804f0f4100000012d8d9be4100000012d8daf6c10000000e22a3c3e1000000087b2c500100000005a772e001000000087b31ce4100000005a7768981000000000000000,0x9000,4⟩,
  ⟨⟨[0,0,1,1,7,5,47],⟨[0,1],[]⟩⟩,[(34870,.height 6),(35242,.vote 4 5),(19926,.nested 4 5),(9963,.successor 5)],0x10000001c64801581000000187edc93810000001bd5fe26810000001644c9db010000001a71b0294100000015b6444281000000190d65d581000000137c318a010000000b226144010000000859c8f301000000187ee55d81000000128ead1881000000137c3708410000000deb02bcc10000000859c8f301000000059130a201000000059137f501000000000000000,0x12000,4⟩,
  ⟨⟨[0,0,1,1,7,5,55],⟨[0,1],[]⟩⟩,[(23227,.height 6),(32936,.vote 4 5),(5978,.successor 2),(13948,.wait 3 4 3),(15941,.nested 4 5),(7970,.successor 5)],0x100000012d4f9c301000000110ce8c081000000110cdbef410000000e7e2132210000000bef7459a10000000a3af57dc10000000a3aea814100000008866e64810000000b5deab981000000051d762b010000001067bee9a10000000ced132c4100000008d3247441000000067398d68100000008867b9ec100000003690336010000000368f94901000000000000000,0x2000000,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,0,1,1,7,5,63],⟨[0,1],[]⟩⟩,[(26584,.height 6),(73416,.vote 4 5)],0x100000017c498400100000014cc05380100000014cc05380100000011d372300100000014cc05380100000011d372300100000011d37230010000000edadf28010000000be24c200100000008e9b918010000000edadf28010000000be24c20010000000be24c200100000008e9b9180100000008e9b9180100000005f1261001000000000000000,0x40000000,4⟩,
  ⟨⟨[0,0,1,1,7,7,2,2],⟨[0,1],[]⟩⟩,[(15433,.height 7),(14585,.vote 4 5),(24991,.vote 5 6),(14032,.vote 6 7),(4236,.both 3 4),(6777,.nested 4 5),(9060,.nested 5 6),(10886,.nested 6 7)],0x1000000114f2205010000000f0fd580410000000dc2f2fec10000000d3698fba10000000c29f9d3c10000000bbf9fe0010000000aa24b71010000000a29fdce0100000008a3b5bde1000000061933f801000000079f660d410000000514e9fc010000000514f7b7a1000000030c92a9010000000a17de25810000000889014961000000079f8702c100000005ea0e980100000005150573410000000492ee9441000000028a866c810000000492cfbac1000000028a6cb741000000028a7a72e100000001042e72010000000bb822920100000009faed464100000008a3c7faa1000000072ccedf0100000006194406010000000515132ee1000000030ca8a2010000000492dab741000000028a75df01000000028a839aa1000000010435c5010000000725309b8100000005ea16324100000005150bc921000000039e12ad81000000030ca2b701000000028a8cc26100000001043d1801000000028a730d2100000001042887010000000104338381000000000000000,0x76872c00000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,2,3],⟨[0,1],[]⟩⟩,[(11634,.height 7),(14559,.vote 4 5),(30593,.vote 5 6),(21319,.vote 6 7),(2832,.both 3 4),(4531,.nested 4 5),(6057,.nested 5 6),(8475,.both 6 7)],0x10000000c587542210000000ae63d26610000000a2dfbe64100000009949c8ae1000000091f4cb7110000000899ec080100000007fbfd3ec100000007757deca1000000065b51e8a100000004932d78e1000000059811303100000003cff0cfa100000003cff56381000000025eced5a100000007050b536100000005e9d3869100000005585a56110000000433e19651000000039ad86f31000000034e7d3f1100000001e7f586b1000000034e75999100000001e7ef277100000001e7f3bb5100000000d8671be100000006ac399b0100000005c6cc8d7100000004cc1c0a910000000413e17d210000000365e907110000000209f82541000000030edbdc9100000001b2ef09f100000001b2f39dd100000000ae009de100000003f43723810000000365ca64e1000000026b19e2010000000209dfa38100000001b2e77c6100000000adf6e98100000001b2e11d2100000000adf1d08100000000adf57a01000000000000000,0x1e72c03d4ed00080004000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,2,5],⟨[0,1],[]⟩⟩,[(10710,.height 7),(17209,.vote 4 5),(32104,.vote 5 6),(21896,.vote 6 7),(2339,.both 3 4),(3742,.nested 4 5),(5002,.nested 5 6),(6998,.both 6 7)],0x10000000b794a91e10000000a194d2bf100000009c5d25271000000090549d5f100000008c3ec02910000000818ce9cb100000007d140bdb10000000725379a21000000061cafe451000000048470cdc1000000055bf38d0100000003c3b2b46100000003c3bbdc2100000002734faf4100000006bd09fd9100000005a4def78100000004c8b0eec100000003f4bfd3310000000348fb30810000000319be0f7100000001e1db76710000000319bc39c100000001e1d9ef0100000001e1e316c100000000f1d577c1000000050ca6fbb100000004c5093b1100000003910022d1000000035de1bb2100000002ce44c13100000001aef0668100000002867325c100000001671d090100000001672630c1000000008fa4bfc100000002ce489bf100000001aef37be1000000016728e1d1000000008fa6e7010000000167275a71000000008fa5ade1000000008fad00e1000000000000000,0x3ccb03d479cb484000000040000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,0,1,1,7,7,2,7],⟨[0,1],[]⟩⟩,[(9775,.height 7),(1173,.vote 3 4),(23404,.vote 4 5),(29367,.vote 5 6),(19437,.vote 6 7),(2179,.both 3 4),(3486,.nested 4 5),(4660,.nested 5 6),(6520,.both 6 7)],0x10000000a9237e821000000095018101100000008e2549991000000086587ecf100000007e9a4fd310000000756e229f100000006f8cce8f10000000679bec2e10000000589181b9100000004128fff01000000050a3a8cb10000000364c5b2910000000364ceda51000000023132e501000000064f10fae1000000054fde18510000000495ddc221000000039b2cdf210000000300f66d9100000002d20a41d100000001b263fac10000000300f3010100000001b25db09100000001b266d85100000000d5ac7d0100000004a3ffba7100000003230ccee1000000029d3c661100000001918a8801000000028c9dd121000000014e967a11000000014e9fa1d10000000085d9eb0100000002cf8503f100000001917f0de1000000014e9b9a910000000085d6b2010000000180ec46f10000000085d1a9e10000000085d8fce1000000000000000,0x75079eb1eeb73080000008000000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,7,7,2,9],⟨[0,1],[]⟩⟩,[(8801,.height 7),(7035,.vote 3 4),(16732,.vote 4 5),(36592,.vote 5 6),(21603,.vote 6 7),(1638,.nested 4 5),(2948,.nested 5 6),(4652,.both 6 7)],0x10000000aba932f01000000099fe879410000000957e1dd8100000008ead82e6100000008b287252100000007db3fc681000000079d83410100000006c284058100000004a7fa11c100000004622f7181000000046a6d27c100000003a737456100000002d05eca410000000277038a81000000054771e34100000004674ff541000000042cbf48410000000390f6570100000002f87d7621000000026ffc730100000001d3a0ed610000000292ca8d4100000001d3aa1521000000016de4dcc10000000100f8fd8100000003adaa31a10000000356df51c1000000031922cc4100000002bea00f81000000015f4479010000000124c8cba10000000075118f8100000001bd21db81000000015f6b61010000000075215a01000000007528ad01000000000000000,0xf769e000f53dda7808800400080000800000400002c00000000400000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,2,11],⟨[0,1],[]⟩⟩,[(9302,.height 7),(6150,.vote 3 4),(17226,.vote 4 5),(38309,.vote 5 6),(20048,.vote 6 7),(1589,.nested 4 5),(2860,.nested 5 6),(4515,.both 6 7)],0x10000000b4596be010000000a1d817b9100000009d474c011000000094e55b0410000000932c9ebf10000000863d2f1c10000000814ef1201000000073d9caba1000000051d362c3100000004c3b9f06100000004b5c2209100000003f86fa8210000000327f8055100000002bb7eaaa100000005764c9e3100000004870f8031000000044e3d9a3100000003a150f1a100000003184bcdf100000002ad4b924100000001fc2dbc1100000002c080503100000001fc324ff100000001a45daa710000000124e730e1000000033dc295d100000002a9ffe8210000000155045dc1000000011c2dadf10000000071b048e100000001afd996c10000000154ef0d810000000071a3cc010000000071a77581000000000000000,0x81eed3c00f24f769e0040020000000400000000002000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,0,1,1,7,7,2,13],⟨[0,1],[]⟩⟩,[(8441,.height 7),(6739,.vote 3 4),(25422,.vote 4 5),(32750,.vote 5 6),(18344,.vote 6 7),(1472,.nested 4 5),(2650,.nested 5 6),(4182,.both 6 7)],0x10000000a5496b1e10000000947575f81000000090986c241000000089e4b7251000000085305e0a10000000786bfe2c10000000760d74bc1000000068cd32c41000000049990ad61000000044baf4fc10000000443cc78a1000000039465201100000002d34c88a10000000273d49341000000058f9ce66100000004b6fd93e100000003ee2939610000000396ce1a5100000002d18163b100000002687bd80100000001ca416bf1000000027d8fa6e100000001ca384431000000017658d6e100000001054a49c100000002c908ffe10000000277aa0541000000013bd0728100000001072b67b100000000693fffc1000000013bea060100000000695073010000000069492001000000000000000,0xe06a8bcf5aed39869880204000201018000000000000000000000000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,7,7,2,15],⟨[0,1],[]⟩⟩,[(8415,.height 7),(6726,.vote 3 4),(25475,.vote 4 5),(32883,.vote 5 6),(18194,.vote 6 7),(1473,.nested 4 5),(2651,.nested 5 6),(4184,.both 6 7)],0x10000000a4bebd841000000093f680b8100000008fea236c10000000896e8c4e100000008470b0961000000077fed7c010000000748687c810000000686bf338100000004941b790100000004470c918100000004401d0bc1000000039095022100000002cf5d05810000000270b55f01000000058be6be6100000004b40b582100000003ebfda9010000000394294fe100000002cfa36de1000000026592d1c100000001c847fee1000000027b57454100000001c85126a10000000173f2ae810000000103b249010000000277f60f81000000013bf5b6810000000107574ba1000000006950cd01000000013c03a8810000000069541c8100000000695b6f81000000000000000,0x63545e7ad769cc34c400040010006000000000000000000000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,7,7,2,23],⟨[0,1],[]⟩⟩,[(7794,.height 7),(9572,.vote 3 4),(18811,.vote 4 5),(37308,.vote 5 6),(20393,.vote 6 7),(1673,.both 3 4),(1437,.nested 5 6),(3012,.both 6 7)],0x100000009a44aa3a100000008b835a0f10000000875c2ecf100000008030749e100000007682da1d100000006d1f91a5100000006b0bfc0510000000615c182a100000005ebf1f421000000048f3fd201000000035e6dd2b10000000267ce8b0100000003ccaf2b2100000002a361a5810000000509fe7fa100000004514e953100000003cf85566100000002d1dc3f11000000024909bfa100000002e1c41bf100000001e658fb010000000267c871210000000148151be100000001e653c561000000011e4bba810000000201e8e76100000001345ca2810000000100f1d8e10000000066ca30810000000100ef6e210000000066c841810000000066c416a1000000000000000,0x732c03c900c401d24018401d270004000080000000800000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,2,31],⟨[0,1],[]⟩⟩,[(7560,.height 7),(5059,.vote 3 4),(20591,.vote 4 5),(40484,.vote 5 6),(22560,.vote 6 7),(1210,.nested 5 6),(2536,.both 6 7)],0x1000000099231510100000008abe97101000000088b464901000000080e002d8100000007f83444010000000734e458010000000718eac801000000064e9c780100000004f71f918100000004820cb80100000003cfef40c1000000032a8fd181000000032a8fd18100000002aad28f01000000054eaeb9810000000493abf8010000000402eebf010000000347ebfd81000000028ce93c01000000028ce93c0100000001d73baf0100000002d405948100000001b48bd48100000001b48bd481000000012a2429010000000103a03d0100000000568a3d0100000000568bc301000000000000000,0xbb4e003c93b4e004000000002000000000000008000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,0,1,1,7,7,2,39],⟨[0,1],[]⟩⟩,[(10527,.height 7),(24289,.vote 4 5),(37619,.vote 5 6),(14558,.vote 6 7),(3236,.both 3 4),(5177,.nested 4 5),(1358,.successor 5),(3236,.both 6 7)],0x10000000b340e4cc10000000a06e03fc100000009f6ff7f81000000095b77b46100000008b5b2f9e100000007ef4f26c100000007e1b31441000000076a97ee8100000006fc37188100000005166ab60100000007a1b826010000000563a16fe10000000563af2b810000000388f8eb81000000059e8b7d8100000004d4c0a5c100000004921b5ee10000000325f2d14100000003049ece4100000002fd57bac100000001773800410000000465e8a58100000002b1c9da2100000002b1d795c10000000161194081000000037e6c648100000001f0e24ea100000001f0f00a4100000000c6c66a8100000001f0e24ea100000000c6bb6e0100000000c6c66a81000000000000000,0x6d3b358200000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,2,47],⟨[0,1],[]⟩⟩,[(3810,.height 6),(6115,.height 7),(6330,.vote 3 4),(27165,.vote 4 5),(39374,.vote 5 6),(13416,.vote 6 7),(3048,.nested 4 5),(743,.successor 5)],0x10000000b591ef0010000000a3d2a11010000000a3d2a110100000009a300bc01000000098fb0e3010000000873bc04010000000873bc04010000000782d61801000000058e80280100000004f4ce740100000006b55b8e0100000005217ee20100000003da7b10010000000340c95c0100000005b6fe5e0100000005080ac50100000004dae2b60100000003ab9dfe010000000327b9580100000001f70dbd010000000173b4400100000003ee1b7a010000000290bf710100000001cd151c0100000001336368010000000221065e0100000000da028c0100000000da028c01000000000000000,0xa6d3b4d9a4180000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,2,55],⟨[0,1],[]⟩⟩,[(7929,.height 7),(27011,.vote 4 5),(42203,.vote 5 6),(17554,.vote 6 7),(97,.successor 2),(2626,.both 3 4),(123,.both 6 7),(2457,.wait 6 7 6)],0x1000000094ac0a9d1000000086958d5a1000000084c68441100000007abb30811000000074b5fd15100000006bdeeca1100000006a5209671000000061c8e8fe1000000068d61c15100000004d9eb150100000003cdbb52a1000000028856d8110000000491c5a74100000003068337610000000490c9713100000004000c4cd100000003ab25d79100000002bd619991000000026cac0f3100000003236f592100000001cb5df3f1000000028103f24100000001402677310000000248de48e1000000013296ebe100000001934c599100000000a1555fa100000000a14e1b41000000000000000,0x10366c9040000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,2,63],⟨[0,1],[]⟩⟩,[(7295,.height 7),(5019,.vote 3 4),(26757,.vote 4 5),(42852,.vote 5 6),(14888,.vote 6 7),(3188,.both 6 7)],0x100000009282785410000000850bd2601000000084118b0c100000007c11ee74100000007b062676100000006e9ba85c100000006dc522141000000061250268100000004c4df624100000004637b680100000003bc801be100000003160aa3c100000003160aa3c100000002b4a6a9810000000428394b4100000003b2b8ba41000000033d38294100000002c7b79841000000025237074100000001dcb67641000000016735e5410000000252370741000000016735e541000000016735e54100000000f869868100000000c3d39c81000000000000000,0x1b83b3769d950800000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,2,66],⟨[0,1],[]⟩⟩,[(16830,.height 3),(34925,.height 7),(2014,.gap 3 6),(15075,.nested 4 6),(15075,.nested 5 6),(16082,.successor 6)],0x1000000320408cb5100000029978d77d100000023a7181a3100000021b1dafe810000001d3389cb010000001d7b9601c10000001834113cc1000000172a3c4241000000172a40d6210000000e0a14d6c1000000172a40d6210000000e0a14d6c10000000e0a1a550100000006514ec3010000002ca9dc8ec100000024da9cece10000001d7bafa44100000018bea1cd5100000012f40d3e8100000012f412bcc10000000a879100a100000012f412bcc10000000a879100a10000000a8795948100000004363482010000001f101c825100000018bebb6fd100000012f42337810000000ebdde3ac10000000a879ebc410000000a87a3502100000004363f7e810000000a87a3502100000004363f7e810000000436432801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,2,67],⟨[0,1],[]⟩⟩,[(16802,.height 3),(34929,.height 7),(2037,.gap 3 6),(15071,.nested 4 6),(15071,.nested 5 6),(16090,.successor 6)],0x100000032011f8e11000000299528109100000023a44fd27100000021aff045810000001d311b3c010000001d79f486c1000000183217ddc10000001728f9fe410000001728fe92210000000e094ca4c10000001728fe92210000000e094ca4c10000000e0952230100000006510585010000002d442984e100000024d8395a610000001d79c894c100000018bd0d239100000012f2d9a08100000012f2df1ec10000000a86ec352100000012f2df1ec10000000a86ec35210000000a86f0c9010000000435f9ea0100000018bd0d239100000012f2d9a0810000000ebcdde1c10000000a86e7a1410000000a86ec35210000000435f640810000000a86ec35210000000435f640810000000435f9ea01000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,0,1,1,7,7,2,71],⟨[0,1],[]⟩⟩,[(16689,.height 3),(34943,.height 7),(2132,.gap 3 6),(15057,.nested 4 6),(15057,.nested 5 6),(16123,.successor 6)],0x100000031f48d79f1000000298aaca771000000239827f1d100000021a769a7810000001d26310b810000001d72793e4100000018291fb9410000001723118ac100000017230cf6e10000000e05bcc74100000017230cf6e10000000e05bcc7410000000e05b74901000000064f5564010000002ddaa255010000002570c182810000001d7292e0c1000000193d9ece0100000012ee371a8100000012ee319c410000000a844fdf6100000012ee319c410000000a844fdf610000000a844b4b810000000434e3980100000012ee4d13810000000a8466c2c10000000a84622ee10000000434f5e7810000000a84622ee10000000434f5e7810000000434f23e01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,2,75],⟨[0,1],[]⟩⟩,[(22415,.height 7),(7359,.gap 3 6),(28114,.nested 4 5),(28333,.nested 5 6),(13779,.successor 6)],0x1000000197951b3e100000014a325a8210000000fe7ce33c100000010960fe1e10000000dd5c915210000000fa6572b410000000afc97cdc10000000c6bcc520100000005578b3f6100000002d25d89810000000c724aeb01000000090b65b30100000002d59cd6010000000113cd78010000001fac9d0dc100000019edb9d00100000014f7ecd7c100000014021d4aa10000000fdedb3f6100000007e7f9d1410000000473fe12e10000000ff86e2f010000000bb72e8701000000048a51b60100000001ee27e8010000000e4ab9e9410000000b1e8bd20100000001a1d68d8100000007dadeb701000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,2,79],⟨[0,1],[]⟩⟩,[(22272,.height 7),(7283,.gap 3 6),(28154,.nested 4 5),(28391,.nested 5 6),(13900,.successor 6)],0x1000000196d82a1a100000014978d84610000000fd9ecbc41000000108af7eaa10000000dce115fe10000000fa65ad4c10000000af4da9a410000000c6a238401000000054c4ea92100000002cc36d4810000000c6437670100000009063f570100000002c940c601000000010c0548010000001f704ed24100000019b912cf0100000014cb364f4100000013e167e0e10000000fc3e9aa2100000007c9ff41c100000004636f2ea10000000fccd413010000000b9bd49301000000046f4fa60100000001df0cb8010000000b2520640100000001a3b2a08100000007ddbb2301000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,2,87],⟨[0,1],[]⟩⟩,[(20268,.height 7),(5078,.gap 3 6),(29233,.nested 4 5),(30076,.nested 5 6),(15344,.successor 6)],0x100000018a8bd66c100000013d6c085c10000000eba854bc10000000fd5dadd810000000e1063d4410000001032f95dc10000000b16be23c10000000cc35c1781000000048fb2aa01000000029fc4a8010000000b4b89278100000008ec32a38100000001e3db300100000000a71570010000001b93c8b001000000164205d90100000011c15a3ac100000012490b2b010000000e59a7eec1000000062831dc0100000003b649ed010000000ca7f37d8100000009d189938100000002cb6617010000000119c0e80100000003c14dc00100000001de7a3c01000000012290c401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,2,95],⟨[0,1],[]⟩⟩,[(20498,.height 7),(6324,.gap 3 6),(28504,.nested 4 5),(29196,.nested 5 6),(15477,.successor 6)],0x100000018f4d25481000000141ebe16810000000f077d468100000010148a3a810000000d805f8b010000000fbc4aad010000000aa509dd010000000c67052d0100000004d0a0fa81000000028cf8a5010000000ba83f490100000008ba7ccf01000000022d95b30100000000a9aff1010000001c917fdc010000001738c93c0100000012abf2fe0100000011df0fd2010000000e0727f0010000000662c4fa0100000003a2b0d6010000000d98bfc70100000009a5b889010000000318d16d01000000011f4dce0100000001c93faa01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,2,103],⟨[0,1],[]⟩⟩,[(22117,.height 7),(5638,.gap 3 6),(27827,.nested 4 5),(30202,.nested 5 6),(14216,.successor 6)],0x100000019e6dd388100000014ff58de010000001021dba70100000010dedd45c10000000f1d6ef38100000010ec150fc10000000c0e97d8c10000000d6ce769810000000581c30c4100000003526914010000000b823d0f8100000008e0cf9981000000025d13e70100000000fe4255010000001f6c3d8fc100000019b0c7654100000014bc59fd0100000014f39871c100000010a078fb8100000007b75c238100000004de1706010000000e956f47010000000b4e8a328100000003c8627e8100000001c4194e010000000a4b8f5e8100000007c657968100000001429be401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,2,111],⟨[0,1],[]⟩⟩,[(22951,.height 7),(6797,.gap 3 6),(27275,.nested 4 5),(29326,.nested 5 6),(13651,.successor 6)],0x10000001a3ab881810000001551c5f10100000010a1251a01000000112be964c10000000ed9ffc48100000010904cf7c10000000bdfac20c10000000d2ce7228100000005d3d83b410000000359c367010000000c0504108100000008dfc09a8100000002c5d1de0100000001257bd6010000002105e870810000001b2096f10100000015fe5b75c10000001562bf08c10000001102fa448100000008ad8c6e41000000053718ab010000000fdb1732810000000bc7291a8100000004a32722010000000214267801000000079edc2a81000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,2,119],⟨[0,1],[]⟩⟩,[(20655,.height 7),(6331,.gap 3 6),(28000,.nested 4 5),(29442,.nested 5 6),(15572,.successor 6)],0x1000000195144b64100000014723853c10000000f520308c1000000105b7179410000000dc4be984100000010031674810000000ae2e129810000000ca1713b01000000050ccda44100000002bd10a8010000000b869a01010000000898191901000000022fa50b0100000000ab6765010000001cc0305fc1000000175cb42e4100000012c17d84c10000001268c8c7410000000e82b3bec1000000068040958100000003abf5e2010000000d10a678010000000986fe530100000003306495010000000122da0201000000016a434201000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,0,1,1,7,7,2,127],⟨[0,1],[]⟩⟩,[(20842,.height 7),(6401,.gap 3 6),(27293,.nested 4 5),(29727,.nested 5 6),(15737,.successor 6)],0x100000019cde7c16100000014e2bf65210000000fb50568a100000010bace02a10000000e14577ca1000000105979ef010000000b2bbff2810000000ce8aadf81000000055e0f56a100000002fa30d9810000000b5c2886810000000865d0c8810000000233efad0100000000abdc95010000001d5829b56100000017e7da6f21000000133ac222a1000000128804fe810000000e920f050100000006d3b5a2a100000003eab03b810000000d56f5bc810000000956502a8100000003246f0f0100000001241c4601000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,3,2],⟨[0,1],[]⟩⟩,[(14346,.height 7),(15090,.vote 4 5),(25470,.vote 5 6),(16317,.vote 6 7),(3937,.both 3 4),(6300,.nested 4 5),(8421,.nested 5 6),(10119,.nested 6 7)],0x10000000f9e9011610000000e004119b10000000ccad5acb10000000c48587f110000000b4ebc82d10000000aebd8595100000009e2a0d7510000000972c5da210000000807e9392100000005ab44a881000000071612d5a100000004b96f39a100000004b95cea2100000002d5a7d28100000007eeeb7a510000000715e16561000000057f4c804100000004b94606c100000004404cebb1000000025c9fa16100000004406584e1000000025cb42101000000025ca1d18100000000f1def2010000000a6c45de610000000946e65fb10000000807ed3e1100000006ab6d185100000005ab4a122100000004b95cea2100000002d5a7d281000000044075ffa1000000025cc1dca1000000025caf8d2100000000f1e9ee81000000057f3ea5b100000004b93a7b51000000035cba559100000002d58c46a1000000025c9415e100000000f1d3f581000000025ca8959100000000f1e45ba100000000f1d5b5a1000000000000000,0x1da0e580000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,3,3],⟨[0,1],[]⟩⟩,[(13159,.height 7),(15149,.vote 4 5),(26138,.vote 5 6),(19155,.vote 6 7),(3612,.both 3 4),(5779,.nested 4 5),(7725,.nested 5 6),(9282,.nested 6 7)],0x10000000dcee640c10000000cd7a80dc10000000bbbd24f810000000b4427c3210000000a5f18c3610000000a046b914100000009112212c100000008aa909e01000000075dcba5c10000000533224381000000067fee9dc10000000455455d41000000045549f12100000002998f4d010000000746ff0761000000067fee9dc1000000050ae83c810000000455455d4100000003e65c0c81000000022aa08ee100000003e65ba741000000022aa03a81000000022aa4ce6100000000ddd7fe0100000008827017c1000000075ddbcc21000000061e1f9a41000000053330a601000000045557acc100000002999a498100000003e666a3c1000000022aa96241000000022aadf62100000000dddf5101000000050af2d3c100000004554e30a1000000031591fec1000000029992b301000000022aa9624100000000dddba781000000022aa90de100000000dddb640100000000dddf0d81000000000000000,0xe68396000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,0,1,1,7,7,3,5],⟨[0,1],[]⟩⟩,[(9067,.height 7),(1728,.vote 3 4),(23172,.vote 4 5),(28939,.vote 5 6),(22245,.vote 6 7),(1921,.both 3 4),(3073,.nested 4 5),(4108,.nested 5 6),(5747,.both 6 7)],0x100000009a02d6d2100000008ca469f610000000885b75a6100000007f88e1071000000078077a9c100000006ec2d89b100000006b16997b1000000061c5da941000000053b5e734100000003e452ec6100000004b836ec21000000033e3e8c31000000033e4c47d100000002223d1ca100000004fa4be9f1000000044f456f71000000035aee068100000002c618538100000002a3320dc1000000019f29d21100000002c611adf1000000019f1fa181000000019f2d5d2100000000d62460e1000000043eb2b9610000000434ea5c8100000002edc5e3c100000002c3cc25c1000000024ddf20310000000161e5c9c1000000024dd5a6710000000126e39a010000000126f155a10000000075f45ae10000000298131e710000000161ef15210000000126fc3d010000000075fd14010000000161e9c3e10000000075f4ed210000000075ffe9a1000000000000000,0x3683dd0f3adcc2000000020000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,3,7],⟨[0,1],[]⟩⟩,[(8959,.height 7),(1873,.vote 3 4),(23881,.vote 4 5),(30491,.vote 5 6),(21264,.vote 6 7),(1750,.both 3 4),(2800,.nested 4 5),(3744,.nested 5 6),(5238,.both 6 7)],0x100000009a94227c100000008d269cc81000000087a3a3c210000000803a028e10000000797ddab5100000007024e3d2100000006b6b7c1610000000630fb8201000000054ff19831000000040372d4c100000004ba7b9f81000000035821fec1000000035821fec1000000024169134100000004e513c0d100000004314da64100000003548ddc2100000002b8fd48e100000002a3068c4100000001ac26ce3100000002b8caee4100000001ac0da0e100000001ac0da0e100000000eaf261c100000003e25d7101000000028531fb010000000219a1421100000001429baf8100000002198157c1000000010cc40a61000000010cc40a61000000006b844fc1000000026a0e59e10000000142a50bc1000000010cd67ab1000000006b93100100000001427cc341000000006b7eebc1000000006b7eebc1000000000000000,0xda0f3d63ce5b8e10000000400000000000000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,7,7,3,9],⟨[0,1],[]⟩⟩,[(7532,.height 7),(7529,.vote 3 4),(24751,.vote 4 5),(32203,.vote 5 6),(21449,.vote 6 7),(1158,.nested 4 5),(2085,.nested 5 6),(3291,.both 6 7)],0x1000000094f6516e1000000088dbc7791000000085aca8ca100000007de618381000000079cca3c2100000006df20aa4100000006b375e0e100000005f329f9210000000450d6ef3100000003fa1b24e100000003da57a751000000034c5ac4a100000002b87301d10000000253dfeda1000000038d791c71000000036409cfb100000002d07dffa100000002775927d100000002421a2db100000001a64082e10000000241feb67100000001a62a89e10000000172edadf10000000100834fe1000000029a39acc1000000025cd1c2d1000000023126f97100000001f11cb9a100000000f891354100000000cf1825910000000052d94de1000000013ad9324100000000f890d0010000000052de99810000000052d39d01000000000000000,0x71008001a605e795da738698820030000600200000e00000000000000000000000000000000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,0,1,1,7,7,3,11],⟨[0,1],[]⟩⟩,[(7615,.height 7),(7375,.vote 3 4),(24980,.vote 4 5),(32464,.vote 5 6),(21353,.vote 6 7),(1101,.nested 4 5),(1983,.nested 5 6),(3129,.both 6 7)],0x1000000096f0f8ca100000008a9f50a31000000087750ec7100000007fd09538100000007ae36983100000006fd5c720100000006c6acbe41000000061006a8e100000004754d65110000000415db1fa100000003eaaa55310000000356af3c6100000002d70aa3f1000000026a6f7fe10000000387d5171100000003606a25d100000002c7262c210000000278d6cd61000000024cb47b9100000001ab8587a1000000024c7d8d1100000001ab5995a100000001879dc551000000010dd9c2a1000000023f08863100000001d89f9e6100000000ec4dd7c100000000c4dadd21000000004ebbfaa1000000012b76990100000000ec6bae81000000004ed5e281000000004ebfe981000000000000000,0x7001a605e72bb4e61a6200008040200100e0000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,3,13],⟨[0,1],[]⟩⟩,[(7337,.height 7),(7209,.vote 3 4),(25125,.vote 4 5),(32915,.vote 5 6),(21808,.vote 6 7),(994,.nested 4 5),(1789,.nested 5 6),(2824,.both 6 7)],0x1000000092399ae4100000008646be381000000083aaff7c100000007ba86dc81000000077364882100000006ba9c9e4100000006a1051ac100000005e303230100000004630be70100000003ff9eec8100000003cb77410100000003389d720100000002d2a0dc81000000026353650100000003ea4101c10000000333d220410000000310443001000000025c378441000000023aff6541000000019c46ee01000000023b088d01000000019c4e410100000001894ad781000000010e1ce30100000001e1831d4100000001aa8f970100000000d548438100000000b1bee1810000000047199f0100000000d542ba010000000047150581000000004718af01000000000000000,0x1c43540bcf2bb4e70d31400100c0020804038000000000000002000000000000000000000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,7,7,3,15],⟨[0,1],[]⟩⟩,[(7531,.height 7),(6687,.vote 3 4),(25667,.vote 4 5),(33881,.vote 5 6),(20729,.vote 6 7),(976,.nested 4 5),(1757,.nested 5 6),(2773,.both 6 7)],0x10000000954e3a0f1000000088fd2e3c10000000864e5003100000007f434a98100000007ab6fa9e100000006ef91e6a100000006cac5ff0100000006128527e1000000049024c1d100000004252c122100000003e8992c31000000034f0f5c6100000002f4445831000000027da2146100000003fd9bda1100000003411e11510000000322dddc910000000268b74fe1000000024cc593d100000001a7905b21000000024cbc6c1100000001a7890821000000019e36b011000000011bead82100000001a2d9c76100000000d16b89c100000000ae825b210000000045cc642100000000d1749b010000000045d2c1810000000045cf1801000000000000000,0x3c6a86f5e4dbb4e70d314001040208060e0000000100000080000000000100000000000004000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,0,1,1,7,7,3,23],⟨[0,1],[]⟩⟩,[(7012,.height 7),(11408,.vote 3 4),(18206,.vote 4 5),(37640,.vote 5 6),(22479,.vote 6 7),(889,.both 3 4),(764,.nested 5 6),(1601,.both 6 7)],0x100000008e768a70100000008297e992100000008062b6de100000007771757410000000724cc05a10000000682dd04e10000000671336f4100000005ccb89c61000000053363f0a10000000458f57e2100000003b6f1c93100000002e1c875b10000000353282ac100000002af5554e100000004381d04c100000003a105ffb100000002c81bea21000000022d47be7100000002322c628100000001a9a4f1a100000002e1c398b100000001a4aa997100000001a991a6e1000000013c5a6da1000000011122465100000000a3e6354100000000888b1bd10000000036a079a100000000889116410000000036a5420100000000369b9ca1000000000000000,0x238c601e480b9002ea402e100ba4e000000000000000800000000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,3,31],⟨[0,1],[]⟩⟩,[(6011,.height 7),(5555,.vote 3 4),(19710,.vote 4 5),(40726,.vote 5 6),(27273,.vote 6 7),(164,.nested 5 6),(562,.both 6 7)],0x100000007ee5a71210000000744bb65c1000000073f3cc8a100000006a5cd5cc1000000069fea46b100000005f778a62100000005f2c2fae1000000054923ef81000000048277782100000003ec7a824100000003c7fc80310000000325ce0ae10000000325ce0ae1000000028d73ffc100000003d4a72ba10000000335b922a10000000293f600a100000001f232dea100000001f232dea100000001519e4741000000030caae1a100000001d4df8ba100000001d4df8ba1000000013a286b41000000003e0140810000000019232941000000000bbaee01000000000000000,0xf769d0037993b4782800d00180068000000000400000090000000000000120000000000000009000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,3,39],⟨[0,1],[]⟩⟩,[(9608,.height 7),(280,.vote 3 4),(23961,.vote 4 5),(39571,.vote 5 6),(16548,.vote 6 7),(2700,.both 3 4),(4320,.nested 4 5),(311,.successor 5),(2700,.both 6 7)],0x10000000a60ff48c10000000959772c41000000094c37b181000000089780c1010000000847cf5361000000078aafdc01000000077f54e08100000006ecd8250100000006a82e050100000004fb42cc010000000784dc4841000000056ab93881000000056ab9388100000003af873681000000047ace0801000000040bc47e8100000002fef3998100000002b408c44100000002b408c44100000001684d2ec10000000444d38cc100000002b55c9c4100000002b55c9c410000000184d6b98100000002f6581bc1000000019ea068c1000000019ea068c100000000a5d9c38100000001aaa494c100000000a5d9c38100000000a5d9c381000000000000000,0x86d3b34d08c0000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,3,47],⟨[0,1],[]⟩⟩,[(8289,.height 7),(6039,.vote 3 4),(26405,.vote 4 5),(39218,.vote 5 6),(14795,.vote 6 7),(2428,.nested 4 5),(2827,.both 6 7)],0x100000009f220cf51000000090aec384100000008fd0d37110000000876e64a510000000860a66a61000000077c6ac1510000000770870971000000069ab03f61000000051c3355b10000000491c407810000000620c426d100000004dd36c88100000003c0f11fd1000000033681d1a1000000046dac96f100000004065cd5f10000000335fe8cf100000002ab1777f100000001c95b61f1000000014fd219f1000000038ce986f1000000026e9d5d5100000001dac081f100000001446d7be100000001b22512d100000000ada6d9e100000000adaa0201000000000000000,0x1369da6d36441800000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,3,55],⟨[0,1],[]⟩⟩,[(6787,.height 7),(2289,.vote 3 4),(26841,.vote 4 5),(41709,.vote 5 6),(19999,.vote 6 7),(1187,.both 3 4),(1187,.both 6 7)],0x10000000862a8b5f100000007a5793bd1000000079fa63d210000000719d93a8100000006e4391e110000000647bffd410000000642c1fe6100000005a7885d41000000057e2d34c1000000045d1d1f8100000003dcc2b9d100000002eea36a1100000003ae81414100000002d3c42ea10000000499ae9a01000000042f12aa1100000003606a33e100000002e4a76c5100000002996e19a100000001e325df7100000002eea36a1100000001a4382c5100000001d740a0a100000001456d3ee100000000b6483a310000000048e9b0e10000000048e9b0e1000000000000000,0xa076676b2080000000000000000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,0,1,1,7,7,3,63],⟨[0,1],[]⟩⟩,[(6932,.height 7),(4880,.vote 3 4),(27900,.vote 4 5),(36939,.vote 5 6),(23339,.vote 6 7),(11,.both 6 7)],0x10000000910d48551000000084a86f541000000084a79241100000007bee8c54100000007bed9f76100000006f88f5d5100000006f8838571000000063235f561000000056b744cb100000004a583258100000004a4efa64100000003dec17cd100000003dec17cd10000000318d055a100000005f5b888f1000000056a1a58f100000004a4176df100000003de1482f100000003181197f100000002520eacf100000003de1482f100000002520eacf100000002520eacf1000000018c11ade10000000000acf9e1000000000000000,0x429a40400000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,3,67],⟨[0,1],[]⟩⟩,[(9062,.height 3),(35927,.height 7),(8528,.gap 3 6),(14073,.nested 4 6),(14073,.nested 5 6),(18337,.successor 6)],0x10000002904c3a5f100000026d38f6f710000001fe8369f410000001f74470e810000001a54c8de810000001b85ce324100000015d9ec1141000000159ff8dcc1000000159fe1f9610000000d1b222f41000000159fe1f9610000000d1b222f410000000d1b06b80100000005e5c306010000002267489ca10000001b85ce32410000001719875f7100000011b180008100000011b164894100000009d45bed6100000011b164894100000009d45bed6100000009d4450a0100000003ee8204010000001719875f7100000011b18000810000000dc307244100000009d472d0c100000009d45bed6100000003ee94538100000009d45bed6100000003ee94538100000003ee820401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,3,71],⟨[0,1],[]⟩⟩,[(9122,.height 3),(35920,.height 7),(8478,.gap 3 6),(14080,.nested 4 6),(14080,.nested 5 6),(18319,.successor 6)],0x1000000290c47a10100000026d92508010000001ff007f7010000001f78d745010000001a5a97af810000001b89c2c50100000015deb50b0100000015a31cb20100000015a31cb2010000000d1d09db0100000015a31cb2010000000d1d09db010000000d1d09db0100000005e6b4b901000000230324f1010000001b89a92281000000179a984c0100000011b3f2390100000011b3f2390100000009d5c58f8100000011b3f2390100000009d5c58f8100000009d5c58f8100000003ef23260100000011b3dc400100000009d5b3400100000009d5b3400100000003ef14800100000009d5b3400100000003ef14800100000003ef148001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,3,75],⟨[0,1],[]⟩⟩,[(22109,.height 7),(7496,.gap 3 6),(28061,.nested 4 5),(28265,.nested 5 6),(14069,.successor 6)],0x100000014a6180d21000000148a3c17e10000000fb1463dc1000000107db6f8e10000000d91d091e10000000f7ac28d810000000ac1642a010000000c44b3c6810000000541d7d3e100000002b5c151810000000c5e898b8100000008ecd3c58100000002c2ac340100000000fde31e01000000198687f741000000149fea5341000000139a5dd7e10000000f8a368be100000007afda24410000000447130ce10000000faf0f39810000000b6f2f2181000000045f00d80100000001cc0d70010000000e413870810000000b1717dc8100000001a001cd8100000007d7144181000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,3,79],⟨[0,1],[]⟩⟩,[(21992,.height 7),(7434,.gap 3 6),(28093,.nested 4 5),(28312,.nested 5 6),(14169,.successor 6)],0x100000014964fd4410000001480ff49410000000fa59513c10000001074db36010000000d8ba374410000000f7af3fdc10000000abb30a3c10000000c438028810000000538d3c88100000002b0d937010000000c532dd48100000008e8adc28100000002b8b00d0100000000f7907701000000195b3fa4c1000000147b29c181000000137f67aec10000000f7402098100000007973eb40100000004397778010000000f8b35fa810000000b58a3a5810000000448d4930100000001bfa2ba010000000b1c717d8100000001a189a60100000007d95e3181000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,3,87],⟨[0,1],[]⟩⟩,[(20089,.height 7),(5279,.gap 3 6),(29034,.nested 4 5),(30017,.nested 5 6),(15582,.successor 6)],0x10000001382e7fbe100000013d8a87fa10000000eafa702210000000fd5125d610000000ddecc36210000001015d5a6410000000aecd428c10000000ca9481101000000048f3abae100000002918188810000000b3a205e0100000008c889000100000001d9edaf010000000096676b01000000162c0f4a0100000011b2417bc1000000120ad36f010000000e280e2dc1000000062067d74100000003a16bd2e10000000c92adef01000000099f832e0100000002bbf303010000000101e4820100000003d8a390e100000001e5a4f381000000012e111a01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,3,95],⟨[0,1],[]⟩⟩,[(20312,.height 7),(6526,.gap 3 6),(28328,.nested 4 5),(29123,.nested 5 6),(15710,.successor 6)],0x100000013d01a8ea1000000141cbe4ee10000000ef933be610000001010759ca10000000d4b67aae10000000f9ba3e9410000000a781958c10000000c4a11110100000004cd6bc021000000027c72e8810000000b98b63c01000000089886f6010000000223c57e01000000009901ec010000001705dfc981000000128098f841000000119e5ae1010000000dd3c9e9c1000000064b92ddc1000000038ac889210000000d6756da0100000009752b5601000000030069de010000000107541c0100000001ce191e81000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,3,103],⟨[0,1],[]⟩⟩,[(21840,.height 7),(5816,.gap 3 6),(27810,.nested 4 5),(30075,.nested 5 6),(14459,.successor 6)],0x100000014dd327f2100000014e12368610000000ff78fb5e100000010c26a40a10000000ed1975ce100000010b652dac10000000bccbf28410000000d3dff5b010000000569516b210000000331b1d5810000000b77ecae0100000008c6fd7e01000000024ea87f0100000000ea849f010000001954f14381000000146eb854c10000001484792dc10000001044a5e70100000007869ff14100000004a958d3810000000e683006810000000b11d08b0100000003afec498100000001a6581e010000000a5eb6ef0100000007c5204f01000000014ccb5001000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,0,1,1,7,7,3,111],⟨[0,1],[]⟩⟩,[(22601,.height 7),(6998,.gap 3 6),(27210,.nested 4 5),(29199,.nested 5 6),(13991,.successor 6)],0x1000000155b200ba10000001535a37ce100000010735f4461000000111081b5210000000e84fcc46100000010584825c10000000b9603ed410000000cfb5d400100000005bbc227a100000003370b76810000000bf5356f0100000008bdbfc50100000002b3f78e01000000010cefa8010000001aa13c18e1000000159111dc2100000014d8d84cc10000001090e4f20100000008664164a100000004f6823e810000000f8abd21010000000b738c130100000004736e560100000001ecab0c01000000079a35fb01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,3,119],⟨[0,1],[]⟩⟩,[(20457,.height 7),(6633,.gap 3 6),(27859,.nested 4 5),(29252,.nested 5 6),(15799,.successor 6)],0x1000000141a5453c100000014664a20c10000000f33786e41000000104f0898010000000d770a04410000000fcb6408410000000aa0e958410000000c71e80a810000000503781d8100000002a1e2a6010000000b84ab9e8100000008785ae081000000022b447001000000009a7ec8010000001739ec5f4100000012a803e9810000001212b149e10000000e3e8e5f2100000006672595010000000381f5ee010000000d0d49df8100000009586e28810000000327986281000000010a886c01000000017b8b1601000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,3,127],⟨[0,1],[]⟩⟩,[(19732,.height 7),(6819,.vote 5 6),(6445,.gap 3 6),(27066,.nested 4 5),(26429,.nested 5 6),(13510,.successor 6)],0x10000001271856961000000127c8b11210000000dfd6cc9a10000000eca09c4e10000000c4340fca10000000e2672cd4100000009a75485c10000000b2c561801000000045ea9de610000000231bf5f810000000b62aac901000000086c09cd01000000024ce9b80100000000c711ea010000001654644d2100000011fa6706e10000001156d00f410000000db537600100000006400f2c61000000036ba8b3810000000deb8c110100000009a5f321010000000386d30c010000000164069401000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,5,2],⟨[0,1],[]⟩⟩,[(7541,.height 7),(33026,.vote 1 2),(1108,.vote 3 4),(13920,.vote 4 5),(14656,.vote 5 6),(14589,.vote 6 7),(1961,.both 3 4),(3137,.nested 4 5),(4194,.nested 5 6),(5868,.both 6 7)],0x10000000795b01b6100000006b5b8eaf100000006fbb79e71000000064d4dd071000000065ac77c11000000051b7d341100000005577c171100000004b46730a100000003ffc3b08100000002d2a2f88100000003b6c824e1000000025a1f43c1000000025a2cff61000000016948ae8100000004354dc23100000003b6e6fe6100000002c11235b1000000025a38f901000000021e03d1b1000000012d1bb421000000024d782361000000012d074281000000012d14fe21000000007868ad8100000004f96d5da10000000455aa83f1000000042f76c3b100000002fda6275100000002d2c47aa1000000025a555141000000016968f001000000024d8e1c61000000012d199201000000012d274da100000000787753810000000289d51f7100000001695e8021000000012d2b008100000000787a4901000000015ca368f1000000007869ee21000000007874eaa1000000000000000,0x1a83a872a10024000000000001819300000000000000001940e6619524004000000021000000400000,8⟩,
  ⟨⟨[0,0,1,1,7,7,5,3],⟨[0,1],[]⟩⟩,[(7834,.height 7),(33452,.vote 1 2),(913,.vote 3 4),(13345,.vote 4 5),(14724,.vote 5 6),(13984,.vote 6 7),(2037,.both 3 4),(3259,.nested 4 5),(4357,.nested 5 6),(6095,.both 6 7)],0x100000007c0b3ec6100000006f1abb1a1000000073a62ce610000000681c93ab1000000069a08bd31000000054e53bf31000000058ca78eb100000004e33b244100000004278c694100000002eebde16100000003d1949151000000027197adb100000002719c419100000001775cfb2100000004579e364100000003d1b64bb100000002dc9596410000000271b3c9010000000233218b010000000138de96d1000000025a3ee9310000000138d04c410000000138d4e021000000007d23e061000000047ff84fc1000000044ea7c901000000031b324d8100000002eeaba2c100000002718ed7f10000000177524041000000025a28f0310000000138bdfcc10000000138c290a1000000007d153a610000000298dd7cb100000001776bf3a10000000138d9c601000000007d27cb81000000015ff9fff1000000007d1c5ca1000000007d200621000000000000000,0x1941a8650400900000000000c19600000000000001941d432a10020000000400000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,0,1,1,7,7,5,5],⟨[0,1],[]⟩⟩,[(13919,.height 7),(30845,.vote 1 2),(7726,.vote 4 5),(6567,.vote 5 6),(6550,.vote 6 7),(6473,.both 1 2),(3820,.both 3 4),(6112,.nested 4 5),(8171,.nested 5 6),(9818,.nested 6 7)],0x10000000ac062b1310000000a00ff97410000000f4e8092410000000bd64700410000000aa3f64661000000082ba543210000000c11c19ea100000009164ac30100000007caba6401000000058011168100000006dff6320100000004955327a100000004955327a100000002c0030d0100000009ef4f2e2100000006e00c2b0100000007256c5e9100000004956577210000000420050401000000024ab4d6a1000000041fef7b81000000024aa2e4e1000000024aa2e4e100000000eaa93e010000000ad02994d100000007cacb3c810000000806424421000000058020078100000004956a0b0100000002c0155c81000000041ffa7801000000024aac0ca1000000024aac0ca100000000eab0910100000007256750d1000000049561410100000004d0d848a100000002c00e5481000000024ab0a08100000000eab43a81000000024a9eaec100000000eaa5df8100000000eaa5df81000000000000000,0x46a280020090a000,6⟩,
  ⟨⟨[0,0,1,1,7,7,5,7],⟨[0,1],[]⟩⟩,[(9222,.height 7),(35473,.vote 1 2),(218,.vote 3 4),(10236,.vote 4 5),(15267,.vote 5 6),(11045,.vote 6 7),(2398,.both 3 4),(3837,.nested 4 5),(5129,.nested 5 6),(7176,.both 6 7)],0x100000008f3a5ea0100000007f0d8e2610000000869a822a1000000078419358100000007a736ba610000000620bdca6100000006884adce100000005c0db964100000004e3e96cd10000000373ae1e81000000045a00830100000002e069ee1100000002e0655a3100000001b9d119010000000500d67111000000045a0e4f81000000035e3cf8f100000002e0756dd10000000296c782e1000000017030f22100000002a028170100000001703594110000000170310031000000009340d10100000004ed7589010000000373d8524100000002e086915100000001b9ebab8100000002a03e1001000000017047e3910000000170434fb100000000934f770100000002e9df688100000001b9e9ed4100000001703fe7d100000000934cbd8100000001799f8ec1000000009350724100000000934cc8c1000000000000000,0x7358393a841000000d448000001cd072c02040040000,8⟩,
  ⟨⟨[0,0,1,1,7,7,5,9],⟨[0,1],[]⟩⟩,[(8437,.height 7),(29239,.vote 1 2),(7634,.vote 3 4),(12491,.vote 4 5),(18653,.vote 5 6),(11912,.vote 6 7),(2062,.nested 4 5),(3712,.nested 5 6),(5859,.both 6 7)],0x1000000099d6815e100000008ac05a6e10000000906b88991000000085ce279a100000008e91cf88100000006edb3f3a1000000073b71da8100000006259e072100000003cb1f4b3100000003bef7d6610000000408943721000000031f1ced810000000210999a5100000001ebcdfea100000004a85d23f1000000045e9b4df100000003a8c0e85100000003005664d100000001fc245741000000018f965e91000000025a4e73f1000000018f8d36d100000000e997957100000000ac27d2e1000000053641f0b100000003e700beb10000000434bea5910000000374febba100000001ba805dc10000000170b95e5100000000937e58e10000000230846e8100000001ba83b101000000009383ac0100000000937c5901000000000000000,0xeece0393b30400800000000069892000000001da7035d980200000240000000900000002,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,0,1,1,7,7,5,11],⟨[0,1],[]⟩⟩,[(6878,.height 7),(28707,.vote 1 2),(6832,.vote 3 4),(18724,.vote 4 5),(18257,.vote 5 6),(11281,.vote 6 7),(1652,.nested 4 5),(2974,.nested 5 6),(4694,.both 6 7)],0x100000007edca14410000000729021a41000000076e623e8100000006e758050100000007351ec6c100000005ab8ed2c100000005d619efc10000000507dd4e410000000321c63c610000000314a4bfc1000000034deb89d100000002912dcc9100000001b8748ba10000000197953741000000041bf78f21000000038a62fa61000000030337bd5100000002700fafb100000001a38e180100000001489ff8f100000001ecb9c2e1000000014896d13100000000c55333e10000000090b607c100000003205bafe100000002c5052f41000000016282a881000000012766b93100000000762927c1000000016289b80100000000763059010000000076290601000000000000000,0x180ca3b4e8daca0101c000000000040221a98a1000000000004035439cce9b5b3400080000004800000,9⟩,
  ⟨⟨[0,0,1,1,7,7,5,13],⟨[0,1],[]⟩⟩,[(9073,.height 7),(30824,.vote 1 2),(7389,.vote 3 4),(12849,.vote 4 5),(18417,.vote 5 6),(8938,.vote 6 7),(2218,.nested 4 5),(3992,.nested 5 6),(6301,.both 6 7)],0x10000000a3b03b2f100000009376f0ff1000000099d641b7100000008db03d6d10000000960069b410000000758dd554100000007c6f88b81000000069c3394e10000000414432ed100000004073489a100000004567d5ed1000000035b5ed971000000023868f7b10000000210da496100000005023e141100000004b2ef581100000003ef5921b1000000033a3c8b2100000002226240c100000001ada9b7610000000287c8341100000001adb2df2100000000fb2c389100000000b91d81210000000485f3c67100000003b7bd906100000001dbdc0641000000018c9516a1000000009e9f4721000000025ac64d8100000001dbdfbb01000000009e9d7801000000009ea4cb01000000000000000,0x3b4e0e4e982020000034c49000000003b4e1934c20080009000,7⟩,
  ⟨⟨[0,0,1,1,7,7,5,15],⟨[0,1],[]⟩⟩,[(7690,.height 7),(30702,.vote 1 2),(6917,.vote 3 4),(18258,.vote 4 5),(17028,.vote 5 6),(8803,.vote 6 7),(1880,.nested 4 5),(3383,.nested 5 6),(5340,.both 6 7)],0x100000008be8b558100000007e28817810000000835316b81000000079d8dece100000007f2383ac1000000063a31bec100000006810c06c1000000059a48b5810000000375245041000000036a0dd00100000003ad4f8ca100000002d873372100000001e1d69c4100000001c04abe81000000048c3bf70100000003fb7d4e81000000035fc735a100000002bc3c122100000001cf1789c1000000016c276381000000022519fec1000000016c3e46e100000000d4ee6cc1000000009ced3181000000032693ef810000000193463b810000000150223b610000000086705b81000000019342dd010000000086658481000000008677d401000000000000000,0x1188ed34d2500180000004286a482000000010690e6669a4a0000000800000,8⟩,
  ⟨⟨[0,0,1,1,7,7,5,23],⟨[0,1],[]⟩⟩,[(218,.height 6),(7030,.height 7),(27529,.vote 1 2),(4310,.vote 3 4),(17294,.vote 4 5),(23470,.vote 5 6),(13389,.vote 6 7),(1903,.both 3 4),(1635,.nested 5 6),(3223,.both 6 7)],0x100000008684170b1000000079ce3f1e100000007e6c731a1000000074763c2410000000727ff158100000005f6272f81000000061b18cf610000000573b47da100000005726982d10000000414ea156100000002bc4fa15100000001d27e82d10000000366b836210000000243ae822100000003d0bd2e41000000036bcc52910000000279f3f361000000020d02355100000002b9d8ec6100000001b36c06d100000001d27e37d100000000e8a5d91100000001b35bec3100000000e764ad610000000248892401000000015ebc0d4100000001243c84b10000000074e5276100000001244c41910000000074f1be810000000074e4dc61000000000000000,0x18406480031200000000006104000200000000c8c184090620000004000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,0,1,1,7,7,5,31],⟨[0,1],[]⟩⟩,[(6567,.height 7),(26178,.vote 1 2),(5435,.vote 3 4),(18599,.vote 4 5),(24864,.vote 5 6),(13543,.vote 6 7),(1554,.nested 5 6),(3258,.both 6 7)],0x100000008138db6a10000000757ab91a10000000781975bc100000006e6183ac1000000076c145be100000005f45011e100000006183ebf21000000054a65438100000003eb1cbda100000003aeb24c4100000002c9e2c9f1000000024f69c661000000024f69c66100000002054b92c100000003fb7b472100000003653c24a100000002cefd02210000000238bddfa1000000020afd23010000000188be891100000001e03514210000000122dd66210000000122dd662100000000cb0b7041000000014d8ffb81000000006f34b241000000006f269701000000000000000,0x1a60724d304044000000001103090000000000069806134c0080800000048000000001208000000000002,7⟩,
  ⟨⟨[0,0,1,1,7,7,5,39],⟨[0,1],[]⟩⟩,[(4560,.height 6),(7959,.height 7),(45491,.vote 1 2),(19464,.vote 4 5),(4166,.vote 5 6),(3916,.both 1 2),(4248,.both 3 4),(6797,.nested 4 5),(3399,.successor 5)],0x10000000961ac0201000000087cb4ae410000000ae412130100000009783bbf6100000008684ff2c1000000066e1a51c1000000080c3aafc100000006ebde4f81000000063dddb24100000003dd02090100000007228c392100000004963470c100000004962ef281000000028c50300100000006a6ad9c41000000059b485c6100000004514d7ec10000000391615c810000000365d65981000000018771f6010000000496397341000000028c58f0a1000000028c545cc10000000104ece0010000000496397341000000028c58f0a1000000028c545cc10000000104ece001000000028c5d1d610000000104f3e0810000000104f03701000000000000000,0x49d150000004000003019aec4c8000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,5,47],⟨[0,1],[]⟩⟩,[(4902,.height 6),(6863,.height 7),(35601,.vote 1 2),(8791,.vote 3 4),(23093,.vote 4 5),(8004,.vote 5 6),(6863,.both 1 2),(3922,.nested 4 5),(1961,.successor 5)],0x100000008ef447711000000087173b4410000000ce939ba710000000a8362c0410000000a17050ca1000000073c17f1e10000000a4d8065e100000007ab7dcf01000000057a7934010000000461fa900100000006f08d5d0100000004ee44de8100000003a6fb780100000002bd3c9a0100000007faffd8710000000606c72c0100000005eb85d5e100000003d5c291010000000230fd480100000001a4bdf60100000004620cdf8100000002bd45c1c100000001a4bdf60100000001187ea40100000002bd45c1c100000001187ea401000000011885f701000000000000000,0xc11800000000000000468430000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,5,55],⟨[0,1],[]⟩⟩,[(3674,.height 6),(5645,.height 7),(39842,.vote 1 2),(6206,.vote 3 4),(29261,.vote 4 5),(8195,.vote 5 6),(1353,.both 1 2),(3423,.both 3 4),(1600,.nested 4 5),(800,.successor 5)],0x1000000083f0c985100000007652eeed1000000089adc46d100000007c88bde2100000006e607fb1100000005894759d100000006241e05d10000000551da236100000005ae56569100000003ad6b6b0100000004a5bd73e100000002e967147100000004169592910000000261538c81000000047fb87ad1000000041685402100000002db3495d100000002720de1610000000337a74291000000019fd985010000000301499221000000015cd2336100000002615e5c7100000001153bae01000000020d9cb5f100000000d23a5c0100000000d2430261000000000000000,0x3800180000000e000000000000e0000300080000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,5,63],⟨[0,1],[]⟩⟩,[(4637,.height 6),(4637,.height 7),(40067,.vote 1 2),(7042,.vote 3 4),(33392,.vote 4 5),(10226,.vote 5 6)],0x10000000a1d74640100000009141f960100000009141f9601000000084aa670010000000953fb3e01000000074151a201000000074151a2010000000637fcd401000000052ea8060100000004255338010000000467a86b81000000037470040100000003747004010000000297540301000000042553380100000003a0a8d101000000031bfe6a0100000002975403010000000212a99c01000000018dff35010000000297540301000000018dff3501000000018dff3501000000010954ce01000000010954ce01000000000000000,0x70218000000000c00000000000001821800000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,0,1,1,7,7,5,69],⟨[0,1],[]⟩⟩,[(2322,.height 3),(36797,.height 7),(14182,.gap 3 6),(13203,.nested 4 6),(13203,.nested 5 6),(20294,.successor 6)],0x100000020ecf3e3c10000001c8dbfc6c1000000246d54b2d10000001d82b03e8100000017d71b050100000013cf578cc100000019d25099c10000001449cede410000001449d372210000000c4bc306c10000001449d372210000000c4bc306c10000000c4bc88501000000058876bf010000002047062ae100000019d26a3c4100000015abfe6851000000109985328100000010998ab0c10000000938d3a4a100000010998ab0c10000000938d3a4a10000000938d8388100000003b04f2a0100000015ac180ad100000010999b2b810000000ce93b86c10000000938e160410000000938e5f42100000003b05a26810000000938e5f42100000003b05a268100000003b05dd001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,5,71],⟨[0,1],[]⟩⟩,[(2117,.height 3),(36824,.height 7),(14353,.gap 3 6),(13176,.nested 4 6),(13176,.nested 5 6),(20353,.successor 6)],0x100000020ce133a010000001c73f6d301000000245ad60c810000001d73bd570100000017c4096d8100000013bfbe050100000019c5519301000000143fa14701000000143fa147010000000c45932a01000000143fa147010000000c45932a010000000c45932a010000000585c6450100000020c3ad9b0100000019c50bfe810000001616a3e4010000001090faeb010000001090faeb0100000009341fb9810000001090faeb0100000009341fb98100000009341fb98100000003ae7a6a010000001090e4f20100000009340d6a0100000009340d6a0100000003ae6bc40100000009340d6a0100000003ae6bc40100000003ae6bc401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,5,77],⟨[0,1],[]⟩⟩,[(38749,.height 7),(11504,.nested 4 5),(6229,.nested 4 6),(26936,.nested 5 6),(16582,.successor 6)],0x1000000234979e2a10000001ef4dbbba100000024841dfb210000001dba27286100000022331a27010000001c7aab70210000002209edafa10000001b3ff6dce100000013d1700c810000001083ddfc0100000013d173b6010000001083e37a4100000009e8bd8481000000076e8d3901000000220a19a1a10000001b401b7be10000001c628a9a91000000164bad29410000001083ef13010000000c62f179810000001083f491410000000c62f60d61000000076e9bdf0100000004f467ea0100000010b2adeea10000000c62e3bde100000004f459440100000004f45ced81000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,5,79],⟨[0,1],[]⟩⟩,[(38670,.height 7),(11723,.nested 4 5),(5985,.nested 4 6),(27086,.nested 5 6),(16536,.successor 6)],0x1000000233a9860410000001ee83cd64100000024738504c10000001daf5ed7c100000022242480610000001c6ef6eac100000021fa3f19410000001b3618ec4100000013ca3a5881000000107dd5cb8100000013ca41ab81000000107de0c80100000009e51b5781000000076bd56c0100000021fa1327410000001b35f44d410000001d079421810000001643754781000000107dc4b4810000000c5e5471c1000000107dcfb1010000000c5e5d9981000000076bc6c60100000004f28484010000000c5e66c14100000004f28bd70100000004f2932a01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,5,87],⟨[0,1],[]⟩⟩,[(38051,.height 7),(941,.vote 5 6),(287,.successor 2),(19169,.gap 3 6),(4075,.nested 4 5),(18595,.nested 5 6),(18882,.successor 6)],0x10000001fb232b9d10000001b79c2edd100000022bcc1b7210000001cc22440810000001674db756100000012e80b21d100000018299fe5c100000013718efd510000001790b4dd210000000e7e0503c1000000134f86d4d100000009fe0d25210000000e48325401000000066d49d9010000001fe7a4dec100000019cc21a761000000143c82f0010000000f9c383a010000001347d80cc10000000ab6212b210000000f9c3db8410000000790c153810000000ab625bf010000000448dbe6010000000ab6212b210000000448d83c810000000448dbe601000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,5,95],⟨[0,1],[]⟩⟩,[(18965,.height 7),(10193,.vote 5 6),(6195,.gap 3 6),(27971,.nested 4 5),(24576,.nested 5 6),(12100,.successor 6)],0x10000000eba979b410000000c9bffcc4100000010afede4410000000d4f6f77810000000b0fc6b141000000089d70e5410000000cb15efd410000000a021e1981000000036e30e50100000001835a99010000000b8c7b218100000008b6b259810000000248891d0100000000d53b67010000001491573f0100000010696feea10000000f125e4f410000000ba71dfa810000000538f4be0100000002afa599010000000e6ba641810000000a1dde978100000003afb55b010000000188d18601000000009d4c8e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,5,103],⟨[0,1],[]⟩⟩,[(21756,.height 7),(5681,.gap 3 6),(27915,.nested 4 5),(30199,.nested 5 6),(14449,.successor 6)],0x1000000124c13d7210000000fdda2232100000014c86973a100000010ac3dfba10000000ed05344210000000bc9b89f0100000010b47fef810000000d3add5a8100000005553f7aa10000000328f09f810000000b5f9ec18100000008c2e27781000000023b51530100000000e3a6cf0100000019410be141000000145d1eb7410000001488afab8100000010474b648100000007769cd24100000004a5db45810000000e54ca34810000000b10db2e8100000003a0f9620100000001a21c22010000000a56c6768100000007cca2ea81000000014511c601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,5,111],⟨[0,1],[]⟩⟩,[(37338,.height 7),(8900,.vote 4 6),(3978,.vote 5 6),(22629,.nested 4 5),(18103,.nested 5 6),(9052,.successor 6)],0x10000002350706ac10000001f2430bcc1000000222d1d8f410000001d1e4267c100000020e96406410000001bfae923a10000001f03d5f62100000019f4facea100000010792059c10000000d4fd8c0a1000000194a4b6f01000000162102eb810000000ca525b781000000097bdd34010000001e58f610a1000000194a223c210000001a21f5650100000015132190810000000ca50ed421000000097bcae481000000151325d6410000000fce5cd5e1000000097bce8e01000000065289b40100000006528d5d81000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,0,1,1,7,7,5,119],⟨[0,1],[]⟩⟩,[(33135,.height 7),(11846,.vote 4 6),(895,.vote 5 6),(6858,.successor 2),(19996,.gap 3 6),(7850,.nested 4 5),(6280,.nested 5 6),(13138,.successor 6)],0x10000001bfffa710100000019102ff201000000196e8ee1810000001634c9c941000000126a143301000000101fc4fc010000001058883c010000000e382dfc8100000012074d55810000000916e25f8100000015bcc859c10000000d5e11ce010000000ee60a0b0100000006b45b350100000019447ac94100000015970043110000000e92e197410000000bae51d9c10000000ee60a0b0100000006b45b3501000000117518228100000008e5d500010000000b2c85b38100000004783cce0100000004782e2801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,5,127],⟨[0,1],[]⟩⟩,[(19701,.height 7),(6049,.vote 5 6),(6309,.gap 3 6),(27322,.nested 4 5),(26863,.nested 5 6),(13757,.successor 6)],0x100000010317f40e10000000dfdd8d1e100000012914e9e610000000ed7595ca10000000c5f69d96100000009bb6676410000000e4edc42c10000000b496780010000000455be8b210000000230cdac810000000b4f624301000000086d02d3010000000233cb0e0100000000ba6c9c01000000164c33be6100000011f05e0ea10000001167e0f4c10000000dc08bc401000000062b02612100000003643114810000000dc686870100000009a0663b0100000003672e760100000001541e5001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,7,2],⟨[0,1],[]⟩⟩,[(10109,.height 7),(1010,.vote 3 4),(25039,.vote 4 5),(21384,.vote 5 6),(25045,.vote 6 7),(2383,.both 3 4),(3812,.nested 4 5),(5096,.nested 5 6),(6123,.nested 6 7)],0x10000000b214cc9e100000009d94b8dd100000009731b46910000000909c09331000000085de9a79100000007c2900ff1000000076af8f77100000006fe7379e100000005fa1b77b1000000046352cd01000000056a2b84e100000003a80c4e1100000003a81e9d91000000025a84628100000004efa00f210000000341ed6bf1000000030d3e6c9100000001d4103801000000033883f32100000001d400a9f100000001d412f97100000000e414ac01000000063adb17e10000000564e431d10000000507638d3100000003c03309f1000000036e20c9e100000002dbd31db100000001b714c90100000002bded80e1000000016dd8a011000000016deaef9100000000925b0a81000000030724e87100000001b70faa61000000016def837100000000925eb40100000001993826710000000092524261000000009260e861000000000000000,0x10e066647aa4400000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,7,3],⟨[0,1],[]⟩⟩,[(9359,.height 7),(1597,.vote 3 4),(25379,.vote 4 5),(25522,.vote 5 6),(23530,.vote 6 7),(1999,.both 3 4),(3199,.nested 4 5),(4276,.nested 5 6),(5138,.nested 6 7)],0x10000000a36a392210000000953d449d100000008fe14625100000008974fbc9100000008001aa5b10000000764a855f1000000071b286af100000006a70161e100000005b36363f10000000445067401000000051d031511000000038ee40bd1000000038ed65031000000025de0fb01000000048fa6476100000002fa70819100000002daab9b9100000001c767408100000002fa7b8c2100000001c773a39100000001c765e7f100000000f1870e01000000049c3103d100000004586ffd910000000325c896f100000002e0e529e100000002660ab2f10000000170714a0100000002661a516100000001331268d1000000013304ad31000000007ad2df0100000002aa8df11100000001706c8ce10000000132fb8571000000007acb8c010000000170756221000000007ad574e1000000007aca7861000000000000000,0x3107398baac610000000800000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,0,1,1,7,7,7,5],⟨[0,1],[]⟩⟩,[(9777,.height 7),(39224,.vote 1 2),(10433,.vote 4 5),(12412,.vote 5 6),(8154,.vote 6 7),(387,.both 1 2),(2684,.both 3 4),(4294,.nested 4 5),(5740,.nested 5 6),(6896,.nested 6 7)],0x100000009a60a5dc1000000089fd929f100000009469b97f1000000085ee18a01000000084122b3e100000006a80400210000000736f3cc210000000670563a8100000005791ea86100000003dcff980100000004d44f320100000003382c4b2100000003383572e100000001ee7fcc0100000004d4652b0100000003383e9aa100000002e5dbb041000000019c215f0100000002e5d6b901000000019c1d3ba1000000019c26636100000000a4da2601000000060e58d9f100000005790bdf0100000004511e212100000003dceda281000000033823236100000001ee71260100000002e5c0c001000000019c0aec21000000019c1413e100000000a4cb80010000000338439f0100000001ee8b2281000000019c26636100000000a4da2601000000019c22400100000000a4d6d68100000000a4de2981000000000000000,0x4751b60000010800004194358000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,7,7],⟨[0,1],[]⟩⟩,[(6586,.height 7),(33658,.vote 1 2),(1826,.vote 3 4),(17267,.vote 4 5),(16847,.vote 5 6),(12384,.vote 6 7),(1564,.both 3 4),(2503,.nested 4 5),(3346,.nested 5 6),(4020,.nested 6 7)],0x100000007000cbf010000000646e963c10000000646e963c10000000613d413e100000005f102ef8100000004d1a67b8100000004d1a67b81000000048bd8e20100000003e24b902100000002d8bb2d01000000038c4487e1000000025f4d6f01000000025f3fb3610000000185ba8201000000036b2fa941000000021fee4a0100000001fc7ffdc1000000012fa96d41000000021fe806e1000000012fad2981000000012f9f6de10000000092d3e401000000037f1a91e1000000024089520100000001e065f22100000001203f810100000001e076926100000000f03bb50100000000f02df961000000006012ba01000000022ed906e1000000012051240100000000f037212100000000601a0d0100000001204c218100000000601d0a010000000060120d81000000000000000,0x347687ab2401800000000020da380000000000000381ceb0e53964002c000400003200000,9⟩,
  ⟨⟨[0,0,1,1,7,7,7,9],⟨[0,1],[]⟩⟩,[(5273,.height 7),(26954,.vote 1 2),(6978,.vote 3 4),(18386,.vote 4 5),(21263,.vote 5 6),(17706,.vote 6 7),(610,.nested 4 5),(1098,.nested 5 6),(1733,.both 6 7)],0x1000000069c6364e1000000060586c9e1000000060586c9e1000000059a9a5c01000000060cd0a40100000004d7cd93e100000004d7cd93e1000000044d2869e1000000034b7bb85100000002f86c9da100000002c26039b10000000252368d610000000229ab353100000001cf524061000000023944bb1100000001a9ed06e100000001a08fb69100000001291c302100000001a08fb69100000001291c302100000001337c211100000000d1d95221000000018aa5605100000001277ba25100000001277ba2510000000105c321610000000082e0a741000000006d114de1000000002b9f9c210000000082e44d01000000002ba16f01000000002ba16f01000000000000000,0x18ee2001a839c9b34910003a7047802000002000000000000003b9f0090b32b2416007003000800000c00000000ecf803681b9d6b4cc245080e9811c0004000001d9c024524c800400000000400000007b38048d9269840300000000008000000002,10⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,0,1,1,7,7,7,11],⟨[0,1],[]⟩⟩,[(4251,.height 7),(24765,.vote 1 2),(6629,.vote 3 4),(19968,.vote 4 5),(23057,.vote 5 6),(20171,.vote 6 7),(152,.nested 4 5),(274,.nested 5 6),(734,.both 6 7)],0x1000000058daa2fc100000005140aeec10000000510f4aa0100000004a6a6090100000005140aeec10000000420cc6cc1000000041db6280100000003aa39334100000003079db3e100000002aab618c1000000023c1d482100000001d6afce41000000021610122100000001b61232410000000170bdd1e10000000102c6cfc1000000014aa948e100000000e221e0c1000000014a96f96100000000e2133ac1000000012f68f76100000000cc54d2c100000000894eb8610000000078e5e8410000000045b7a081000000003259b0f1000000001d688cc10000000020ac4201000000000ae68701000000000adf3401000000000000000,0xfbf3fbfcff7fcffbfe7feff9ffdcf0541b9d6b666245040003f7e7fdf813d9cb8003c00e9ef03800000000000000000fdfe7f7f9ffdf20480ece5d93091780201fbe7e0071080700000000f73c0010000000003f7f9feff9ff7fcffbfcffece06a03dd726ed338b4c5e00c03fbf9ff013ece5c07803800400000fdfe7fe80701e9934c38000f100800180000001c00000000007f7f9ffb00903d997a4c245e0003ece006000380000001ecc00000000000002,23⟩,
  ⟨⟨[0,0,1,1,7,7,7,13],⟨[0,1],[]⟩⟩,[(5621,.height 7),(28356,.vote 1 2),(6613,.vote 3 4),(18661,.vote 4 5),(21329,.vote 5 6),(15376,.vote 6 7),(717,.nested 4 5),(1290,.nested 5 6),(2037,.both 6 7)],0x100000006f6a0e9010000000655cf7a01000000065e60a22100000005f13123010000000655cf7a0100000005142c9c01000000051cbdc421000000048a474261000000036beb5551000000031acc39a100000002ebc86f71000000027873d6e100000002384a1e3100000001de99da61000000026b74195100000001cb43768100000001b800c491000000013c20822100000001b81c3bd1000000013c367b210000000137e6941100000000d5a52821000000015b568f910000000133b2a1e10000000099dcc14100000000803e408100000000334f8a210000000099c4038100000000333dad01000000003348a981000000000000000,0x20641cc9a642440081c0000000000060245995920140182010000001000000380d42e70d74cc245040c238010000000e03070c8000000000000e024592698401000000040000000002,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,0,1,1,7,7,7,15],⟨[0,1],[]⟩⟩,[(4972,.height 7),(26583,.vote 1 2),(6279,.vote 3 4),(20154,.vote 4 5),(22471,.vote 5 6),(17209,.vote 6 7),(413,.nested 4 5),(744,.nested 5 6),(1174,.both 6 7)],0x1000000065629d04100000005c7e9cc4100000005c7e9cc41000000055c5d5f0100000005c7e9cc4100000004ab69c44100000004ab69c441000000042a6047c10000000353c4936100000002f37330c100000002a6b5a2e10000000232af1fc1000000023f51bda100000001da105b4100000001f9d822a100000001721700c100000001926940e100000001196d3fc100000001924dc9a100000001195746c100000001487425e100000000de42c3c100000000b15538c10000000058aae5810000000049da5a91000000001d8ad3c10000000058b4bd81000000001d953e01000000001d8a4181000000000000000,0x1f6048775c9b699848b00001f41d32c00c1800018000000001fbc0c3d997a4848be0807c0601e00000007800000003f7c090fbbb937b4cc34c5f0403f60fa65807800400003f7810f4934c3c0078003800001c000007f7c0c3ecc9a61e003e000f0000001e000000000002,12⟩,
  ⟨⟨[0,0,1,1,7,7,7,23],⟨[0,1],[2]⟩⟩,[(1377,.vote 2 3),(28481,.vote 4 5),(32648,.vote 5 6),(18444,.vote 6 7),(1701,.both 3 4),(2172,.nested 5 6),(4553,.both 6 7),(9733,.late 2 8),(890,.slope 3 4)],0x10000000af99af7a100000009e6b80bb1000000090f5685e100000008ea84f0810000000817cc6561000000080679bb810000000770ddcea10000000756d3ede100000007595c35610000000584c9412100000003a685cf11000000026fc2d7310000000499612e0100000003127dd7e100000003edd974c100000002bd74f17100000003ab796c21000000024ca14f41000000021bc9eec1000000013912ac71000000024cb40cf1000000013b8cf0a10000000308eeeb3100000001d2226f41000000018480d471000000009b63f6a100000001847502a1000000009b5a8201000000009b698021000000000000000,0x492198d4100000004308800448011200626080800100100100008104000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,7,23],⟨[0,1,2],[]⟩⟩,[(214012,.height 7),(1566329,.vote 1 2),(338728,.vote 3 4),(781571,.vote 4 5),(1203804,.vote 5 6),(875038,.vote 6 7),(1960,.both 3 4),(1684,.nested 5 6),(16874,.both 6 7)],0x10000010400f317e10000010400f317e1000000ece90b12c100000103888de6e1000000d422d76ee1000000d422d76ee1000000bca3a29a810000008eb83417410000008cd69f5341000000887e5e3d310000007128a0ec610000005dc3eb5fc10000005c5abbccc10000006f9a73262100000043013002210000002e753194010000002d483128410000006df4e0c92100000041d4109b210000002d48159e410000002c574b3c410000000939ed318100000007d0bd9e81000000049cefb64100000003ac255441000000012d0e30c1000000007872f6010000000078653101000000000000000,0x3bfff86a406e481b03000fb2ee4b8007e88c16800000000001f7fffff069203dcc9c383ec007e65f725f4007f400b7fe00000007dfffffc0e20d8003e001f4006fc000001b8000002,31⟩,
  ⟨⟨[0,0,1,1,7,7,7,31],⟨[0,1],[2]⟩⟩,[(11633,.vote 1 2),(5105,.vote 3 4),(25719,.vote 4 5),(26706,.vote 5 6),(12706,.vote 6 7),(2815,.nested 5 6),(5899,.both 6 7),(9417,.late 2 8)],0x10000000b0da1cf310000000a0035a4310000000944616d51000000093af2cf9100000009d521dfb1000000084b09fc1100000007ba4989b1000000075e27d8410000000528dc023100000005023b73e10000000363e7f7c100000002ccef9dd100000002ccef9dd1000000028d7fd7a100000004c45d47b10000000331b7e33100000002af9bf801000000021651c3710000000203a89df1000000013a5b69f1000000013a5b69f100000000e21c6be1000000025be6304100000000c946ffe100000000c9583081000000000000000,0x88c91820000119000008000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,0,1,1,7,7,7,31],⟨[0,1,2],[3]⟩⟩,[(19055,.vote 1 2),(5117,.vote 3 4),(23768,.vote 4 5),(24218,.vote 5 6),(11297,.vote 6 7),(2568,.nested 5 6),(5383,.both 6 7),(8594,.late 3 8)],0x1000000092d9ce5b1000000087518c4110000000893d284d100000008f932a8d100000007918be191000000070d71fcd100000006b95b864100000004b57fce7100000004923ae4e100000003182afee1000000028e5f2d11000000028e5f2d110000000254769a210000000459875bb100000002ea1dbdb1000000027374e94100000001e790993100000001d6a829b1000000011eec07b1000000011eec07b100000000ce5fcb6100000002271b82c100000000b7b7036100000000b7ad7c01000000000000000,0x1232460800013000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,7,31],⟨[0,1,2,3],[]⟩⟩,[(3957,.height 7),(49571,.vote 1 2),(3901,.vote 3 4),(12367,.vote 4 5),(17282,.vote 5 6),(11491,.vote 6 7),(462,.nested 5 6),(969,.both 6 7)],0x100000004abc341f1000000044a94176100000004abc341f100000003c95763f100000003c95763f1000000035d790bc100000002bbaa8e9100000002705e0021000000022c51c99100000001ce8f82f100000001ce8f82f1000000017f2fabe10000000221219fd100000001551c9ed100000001551c9ed100000000f123c2a100000001ad79785100000001027ff05100000001027ff05100000000af0cd0a10000000063378e410000000021160aa100000000210b7901000000000000000,0x1541876600d964a001b2b25400664c400c801c00000000,10⟩,
  ⟨⟨[0,0,1,1,7,7,7,39],⟨[0,1],[]⟩⟩,[(2510,.height 6),(6765,.height 7),(48942,.vote 1 2),(2739,.vote 3 4),(27948,.vote 4 5),(5015,.vote 5 6),(2338,.both 3 4),(3741,.nested 4 5)],0x100000008369935c1000000073227b261000000073227b261000000068d3a2a8100000006d5a947610000000548b911610000000548b9116100000004a1ed8dc100000004523acae100000002d5a4290100000005a263202100000003f385cc2100000003f3804de10000000297665281000000044ebbda8100000002ab3f07c100000002a35c0ee1000000016e95370100000003fe75cc7100000002976806710000000297637291000000018318ae0100000002ce1e6bf1000000016710a5f100000001670c1211000000008f9f940100000001aedf28c1000000008fa0f0c1000000008f9d4741000000000000000,0xc00d3b1344c0020000000000000684000000000000600664f614e20000000000800000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,7,47],⟨[0,1],[]⟩⟩,[(2257,.height 6),(5932,.height 7),(44939,.vote 1 2),(8003,.vote 3 4),(31724,.vote 4 5),(5340,.vote 5 6),(1805,.nested 4 5)],0x100000008512509010000000766db02010000000766db020100000006b58780010000000779165dc100000005a4824fc100000005a4824fc100000004c721568100000003a933188100000002d8bb2d0100000004b3528981000000038085e341000000033002ed010000000249b9118100000004705ea50100000003031e01810000000225c286810000000195dd5e01000000033fe823c10000000249ab55e100000001fd25cc0100000001536e88010000000142d01361000000008125860100000000811a8981000000000000000,0xa74a610e00800000000002924280000000000000324f490e921c0000000002000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,7,55],⟨[0,1],[]⟩⟩,[(41,.height 6),(6689,.height 7),(42836,.vote 1 2),(12786,.vote 3 4),(34641,.vote 4 5),(2969,.vote 6 7),(38,.both 3 4)],0x1000000077c6751a100000006bbefc88100000006bbefc88100000005fbcdf31100000006baf4d3d1000000053c097bd1000000053c097bd1000000047ca844b1000000031d2b604100000003162ab701000000047d0e8d110000000313d1086100000002669e45e10000000260c863810000000539ebfe4100000003badac4c10000000243f4fb61000000023e1f190100000003bb2c9841000000023c1b5ec100000001836a8181000000017ebf66010000000005d9acb100000000025896010000000002558dc1000000000000000,0x8034e00011c0080000000004000000000000000a70fffff8000a70000400000780000000000002000000000000002,28⟩,
  ⟨⟨[0,0,1,1,7,7,7,63],⟨[0,1],[2]⟩⟩,[(12346,.vote 3 4),(68423,.vote 4 5),(828,.wait 6 7 6),(18403,.late 2 8)],0x1000000121386cc0100000010050333010000000e7b10fec10000000ea8f9b3810000000d40b60f510000000c93cb91010000000b78eaaee10000000a8780d0810000000876c45f01000000066607ed810000000a8780d081000000066607ed81000000066607ed8100000004554b7c010000000dbfc6030100000009d21fb90100000007db4c940100000005e4796f0100000009d21fb90100000005e4796f0100000005e4796f0100000003eda64a010000000033d29901000000000000000,0x20000000800000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,7,63],⟨[0,1,2],[]⟩⟩,[(260,.height 6),(6796,.height 7),(51120,.vote 1 2),(7198,.vote 3 4),(32553,.vote 4 5),(2074,.vote 6 7)],0x100000006f130f00100000006f130f001000000062613de0100000006fed42601000000056b14c601000000056b14c60100000004a135160100000003e21af781000000031a95160100000004a1351601000000031a951601000000031a9516010000000251b0dd0100000005510bbc0100000003cc2cf4010000000309bd900100000002474e2c0100000003cc2cf40100000002474e2c0100000002474e2c010000000184dec801000000000ee09801000000000000000,0x134430040000000000708600000000010000000002,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,0,1,1,7,7,7,71],⟨[0,1],[]⟩⟩,[(33090,.height 7),(433,.vote 4 6),(14905,.gap 3 6),(11924,.nested 4 5),(21464,.nested 5 6),(18184,.successor 6)],0x10000001c7c3f2f8100000018c988c98100000018c988c9810000001aa714fc01000000136c62e88100000011641bfd8100000011641bfd810000001252e3eb810000001252e3eb810000000b1b06f1010000001252d19c010000000b33b7be010000000b1af0f80100000004ff55c40100000017524bff010000000efe1745010000000efe17450100000008545206010000000efe014c0100000008543fb68100000008543fb6810000000354ed9c010000000efe014c0100000008543fb68100000008543fb6810000000354ed9c0100000008542d67010000000354def6010000000354def601000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,7,79],⟨[0,1],[]⟩⟩,[(31881,.height 7),(13253,.vote 4 6),(14829,.nested 4 5),(26691,.nested 5 6),(13346,.successor 6)],0x10000001d5527c00100000019c508550100000019c508550100000018dbb754010000001b42d9b18100000017b2ba468100000017b2ba468100000016c969458100000010927074010000000dcf50e4c10000001092866d010000000e80385e8100000008493be3810000000636edd50100000016c944a68100000012a4b386010000000dcf3fcdc10000000a5b6f65210000000dcf60c3410000000a5b8adc610000000636df2f01000000042494ca010000000a5b86488100000004249120810000000424a71981000000000000000,0x400,4⟩,
  ⟨⟨[0,0,1,1,7,7,7,87],⟨[0,1],[]⟩⟩,[(30577,.height 7),(8945,.vote 4 5),(10792,.vote 5 6),(15288,.gap 3 6),(3822,.nested 4 5),(15288,.nested 5 6),(15288,.successor 6)],0x10000001b1364a54100000017a894024100000017a894024100000019503edf0100000012885eb74100000010d2f2bc4100000010d2f2bc41000000115b9addc100000012cb7f2a010000000bf5e537010000000fa199a331000000082b668f410000000b640f3b01000000052043f10100000015c9a8dc010000000da2e918810000000f609fe101000000088b0997810000000ca2fdf5810000000631a2da01000000088b099781000000036ad7f601000000088af74801000000036ac95001000000036ac95001000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,7,95],⟨[0,1],[]⟩⟩,[(26218,.height 7),(19093,.vote 4 5),(32216,.vote 5 6),(14982,.nested 5 6),(7491,.successor 6)],0x10000001bb017644100000018c1fd064100000018c1fd064100000017155d3dc100000019984ebf4100000016aa34614100000016aa34614100000014fd9498c100000010be4c7b010000000ea683d6010000000a76eb3901000000085f229401000000085f229401000000064759ef0100000013aacd9b6100000010163097810000000df3ef48810000000a76f460c1000000085f229401000000064759ef01000000064759ef01000000042f914a01000000042f989d01000000000000000,0x8200000,4⟩,
  ⟨⟨[0,0,1,1,7,7,7,103],⟨[0,1],[]⟩⟩,[(1827,.height 3),(32658,.height 7),(15415,.gap 3 6),(19269,.nested 4 5),(15415,.nested 5 6),(15415,.successor 6)],0x10000001bbe3e222100000017e39e732100000017e39e732100000019094550c1000000121bb29621000000102e5f1521000000102e5f152100000010f226b6210000000f6a8524a100000007b5497021000000171bfbe1e10000000f04db72810000000cd8c1630100000005c7fa8301000000171bf2ba210000000f04d41f810000000cd8bd1d4100000005c7f6d98100000013a335f1410000000b8c192b6100000009a28f358100000003daa702010000000b8c06dbe1000000056239ed8100000003da985c01000000000000000,0x200,4⟩,
  ⟨⟨[0,0,1,1,7,7,7,111],⟨[0,1],[]⟩⟩,[(31370,.height 7),(7722,.vote 4 5),(19083,.vote 5 6),(19012,.nested 4 5),(15209,.nested 5 6),(7605,.successor 6)],0x10000001fbb69cfa10000001c39e911a10000001c39e911a10000001a86c188610000001d137a17210000001991f959210000001991f9592100000017ded1cfe10000000fef9e53010000000d47ae9a81000000153f816d8100000011b4e17b010000000a9fc28b8100000007f7d2d301000000153f47bfe100000012975e70010000000a9fa2806100000007f7b9308100000011b4d064010000000d479c4b0100000007f7c42d01000000054fd81e01000000054fd81e01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,7,119],⟨[0,1],[]⟩⟩,[(31940,.height 7),(1055,.vote 5 6),(15970,.gap 3 6),(19629,.nested 4 5),(15703,.nested 5 6),(15703,.successor 6)],0x10000001a2a776f210000001698a7e3210000001698a7e321000000180843dbc1000000113df091210000000f7508cb210000000f7508cb21000000106a1c0d210000000e7ff1dfa1000000075c567121000000160e4dcbe10000000e0a0c99610000000bf038940100000005625ae30100000016347679210000000e1d20f0010000000c02074b4100000005719e5b810000001268043ec10000000aed9bbe8100000008ff9fc88100000003a116ae010000000391cf8c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,7,127],⟨[0,1],[]⟩⟩,[(22341,.height 7),(18082,.vote 4 5),(59577,.vote 5 6)],0x100000018f7cfb6010000001678a157010000001678a1570100000013f972f8010000001678a1570100000013f972f80100000013f972f801000000117a4499010000000efb163a010000000c7be7db010000000c7be7db0100000009fcb97c0100000009fcb97c01000000077d8b1d010000000efb163a010000000c7be7db0100000009fcb97c01000000077d8b1d0100000009fcb97c01000000077d8b1d01000000077d8b1d0100000004fe5cbe01000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,0,1,1,7,7,9,2],⟨[0,1],[]⟩⟩,[(9120,.height 7),(15440,.vote 4 5),(21189,.vote 5 6),(49912,.vote 6 7),(130,.successor 3),(674,.nested 4 5),(1412,.both 5 6),(2124,.both 6 7)],0x10000000a75c6398100000009701a15c100000009672b4241000000086ac7e6c1000000098d500461000000088b5ee0010000000882700c8100000007860d74010000000640fa85c1000000055c41990100000004f01d084100000003f34afa0100000004476273c10000000362ab0d01000000038747f101000000029b3152c1000000036e76a681000000028a2a490100000001f994e08100000001f9a9e98100000001993f4b8100000001aaea1a410000000171dd9c4100000001392b13010000000159c20c41000000012110460100000000a89cfd81000000009083b68100000000a0a3408100000000787a3641000000004844370100000000302c760100000000b1266f4100000000908ae40100000000302aca810000000030354f01000000000000000,0x2f7576586ec8c0fcc99924319220ce4908822007458600710090018000c000300000000020000003000000000020000000000000200000000000000000,10⟩,
  ⟨⟨[0,0,1,1,7,7,9,3],⟨[0,1],[]⟩⟩,[(7982,.height 7),(4119,.vote 3 4),(16252,.vote 4 5),(28595,.vote 5 6),(39737,.vote 6 7),(99,.successor 3),(515,.nested 4 5),(1079,.both 5 6),(1623,.both 6 7)],0x100000009c8c03c4100000008eaa120f100000008e2aa7901000000083fcc6c71000000086e7944f1000000078c60732100000007858d07c100000006a7b3350100000005923a169100000004c68951010000000456dba2910000000378b7270100000003d5eedfd1000000030a355b810000000309321c010000000237ce47b100000002f63afae1000000022acb008100000001bc4fb42100000001bc5cb2610000000172b0d561000000016acd4ef1000000014b602f61000000010844b2f100000000dcefdf810000000080cf2bc1000000006e76d0e100000000934b9ea1000000005c140711000000003734ca610000000024d3b0c100000000875fc851000000006e74cd410000000024cf6f610000000024d5ee81000000000000000,0x1000069b870232020000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,9,5],⟨[0,1],[]⟩⟩,[(8918,.height 7),(31879,.vote 1 2),(11094,.vote 4 5),(14267,.vote 5 6),(25868,.vote 6 7),(239,.successor 3),(1238,.nested 4 5),(2595,.both 5 6),(3903,.both 6 7)],0x1000000097c719ff1000000088422baf100000008948cef510000000794abc61100000009cc1095c100000007c01ea88100000007d088dce100000006d0aa9c01000000055baa33d10000000497aeda8100000004b120b01100000003c0e4ed01000000037b35169100000002b73f8e01000000053df66041000000038a83c441000000030977883100000002c74f606100000001e07fd82100000001e0790861000000012f601e6100000002a7ac5771000000023f7b3d61000000027b58543100000002132a22810000000135d9c98100000001098e7f61000000012718380100000000dd4eb7d10000000084c4caa100000000587f514100000001459ab7d10000000109ac2ec100000000588fdce100000000588c7501000000000000000,0x1801200120820000000000c4000000000000711200882080000030000000030000000002,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,0,1,1,7,7,9,7],⟨[0,1],[]⟩⟩,[(5482,.height 7),(26509,.vote 1 2),(4818,.vote 3 4),(19027,.vote 4 5),(18619,.vote 5 6),(22271,.vote 6 7),(98,.successor 3),(508,.nested 4 5),(1065,.both 5 6),(1602,.both 6 7)],0x100000006c71798a1000000062d0e00a1000000062d0e00a100000005bed4d3c10000000642c0ccc100000005037628e100000005037628e1000000046d0ebde1000000039fd302f1000000031b484c2100000002f18ed611000000025ad8e261000000027262af1100000001edd79c610000000339aa9d31000000021eb61731000000021eb61731000000019a79bb21000000012d746481000000012d6c434100000000e4c0bf41000000014711178100000000da0bc0e1000000007f306591000000006d060e6100000000915735f1000000005ad6d7d1000000003680d0f10000000024561de1000000006d096741000000002459d2a1000000002455c201000000000000000,0x3100242a84a48800030010000000000000000000000303020550a502100200000400000080000000001c0c21a40568528240610018020000080000001800c900000000000000000030002a8500800000000000000000002,8⟩,
  ⟨⟨[0,0,1,1,7,7,9,9],⟨[0,1],[]⟩⟩,[(9414,.height 7),(32707,.vote 1 2),(34067,.vote 2 3),(2319,.vote 4 5),(9834,.vote 6 7),(2064,.nested 4 5),(4326,.both 5 6),(5270,.nested 6 7)],0x1000000085cbaa131000000074f646f31000000074c57c9410000000659ea5a110000000732c02d61000000066dcc10a1000000066dcc10a10000000593173d41000000044638d52100000003c1d5a6a1000000044639b08100000003c1d65d7100000002d09e7961000000026dd752c100000004ba7ed6a100000003f58ab9e100000003f58ab9e10000000352011c6100000001e0ef673100000001e0f01e0100000000ed1f2001000000044a974611000000036f41a601000000036f41a60100000002e2198bd1000000017107d6a10000000171088d7100000000939912c10000000316535ca1000000021eca38a1000000021eca38a100000001bae1c3810000000093a065c10000000093a0f801000000000000000,0x1478028e100000c00002a7014c20000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,9,11],⟨[0,1],[]⟩⟩,[(7381,.height 7),(29986,.vote 1 2),(41556,.vote 2 3),(1056,.vote 4 5),(14402,.vote 6 7),(926,.nested 4 5),(1940,.both 5 6),(2753,.both 6 7)],0x10000000736149f010000000662e8900100000005808a678100000004fb04a62100000004e7006b31000000043c7504a100000004b73cba91000000042ccd144100000003deb07841000000033196aee100000003dedf20010000000331beac6100000002f70ea481000000026b0bf961000000032ceb89110000000276cc16e100000002fd27d8710000000251bc51010000000198c17ca10000000198dc25a100000001146503a1000000018a61b171000000014b107b2100000000a58c3a4100000000a59ce3e1000000004241f22100000000f3651b4100000000c6980a0100000000422e3c8100000000423b9101000000000000000,0x1c8801d1418100800000000030040000008e441468a0c41a040200000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,9,13],⟨[0,1],[]⟩⟩,[(7658,.height 7),(26823,.vote 1 2),(41451,.vote 2 3),(2361,.vote 4 5),(16505,.vote 6 7),(857,.nested 4 5),(1796,.both 5 6),(2548,.both 6 7)],0x10000000781883a0100000006a66f5c01000000051701b8c1000000051e39940100000005b468efc100000004df80b901000000044a6706810000000447b6d3c1000000040b3cb4010000000353600581000000040b49368100000003536abe810000000334beba41000000029b86540100000004a2341601000000031709fa01000000027738f3010000000260b8a44100000001a9adf98100000001a9b51f81000000012f1cd881000000016d101bc1000000013274616100000000993a806100000000993ef821000000003d4ca30100000000e157828100000000b7dd4481000000003d489081000000003d4c2381000000000000000,0x1c80862283200180400000100c080021a011628310040200020004008000002,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,0,1,1,7,7,9,15],⟨[0,1],[]⟩⟩,[(6690,.height 7),(25982,.vote 1 2),(44828,.vote 2 3),(1139,.vote 4 5),(18534,.vote 6 7),(466,.nested 4 5),(976,.both 5 6),(1385,.both 6 7)],0x1000000067059e7c100000005b0f2e1c100000004ca7a5a21000000043224d5c100000004cc130b9100000004100a537100000004100a537100000003753bb6e1000000039c32cf4100000002eff40be1000000039c59fac100000002f0159ee10000000327b17a41000000028c1779e100000003eeb51ed100000002874e48d100000002874e48d100000001dbe722a10000000177f42ea100000001780a90a100000001356122a100000000a68c35810000000053466941000000005354668100000000215534a10000000063e7c3010000000021498601000000002154b701000000000000000,0x73140876360d40882605081d400000000900c0400000418c021d898370441620d207500000100004202000000002,9⟩,
  ⟨⟨[0,0,1,1,7,7,9,23],⟨[0,1],[2]⟩⟩,[(31007,.vote 1 2),(2396,.vote 3 4),(18955,.vote 4 5),(18064,.vote 5 6),(14588,.vote 6 7),(234,.successor 3),(2151,.both 5 6),(4226,.both 6 7),(8380,.late 2 8)],0x1000000099cc7506100000008b3b83a61000000081d7078c100000007e70c516100000008dee8ec210000000772c8ae0100000006f1f8e3810000000680d69c61000000054c968011000000048adaae6100000003982bdef100000002df48a4410000000344deff71000000028318c921000000044f92f7e100000003679c5c6100000002e6cc91e100000002b7bf1c1100000001e47e5341000000016d6d65a100000000ff77934100000001ce73fcb1000000018c73f4a100000000c6340f51000000008429a2a1000000008420af61000000000000000,0x3000120482000000001000000001000000100000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,9,23],⟨[0,1,2],[3]⟩⟩,[(35385,.vote 1 2),(1845,.vote 3 4),(17496,.vote 4 5),(17095,.vote 5 6),(14206,.vote 6 7),(215,.successor 3),(1972,.both 5 6),(3874,.both 6 7),(7913,.late 3 8)],0x100000008322a6a4100000007a4429c21000000076ae7f4c10000000866c62101000000070f566ba10000000695b44d41000000062af318010000000509e27bc100000004519617c100000003732e628100000002c30c2861000000032035d4010000000267ee1c410000000417cbb64100000003397a12a100000002bfd7f4410000000291a5c7e100000001ccac64310000000162d10ca100000000f768054100000001a7f66961000000016b5e080100000000b5b1c6e100000000791e11c1000000007921e481000000000000000,0x30024090400000000000000000101000000000002,6⟩,
  ⟨⟨[0,0,1,1,7,7,9,23],⟨[0,1,2,3],[]⟩⟩,[(1367,.height 5),(1367,.height 6),(1367,.height 7),(62765,.vote 1 2),(17630,.vote 2 3),(4858,.vote 3 4),(4133,.vote 4 5),(1796,.vote 5 6),(4717,.vote 6 7)],0x100000003813ed3010000000333066901000000036db0b881000000030bea3401000000030bea340100000002aa23af810000000222c7960100000001d42d8401000000015ffddd010000000111c573010000000138e1a80100000000eaa93e0100000002238ae60100000001871a120100000001871a12010000000138e1a80100000000c38d09010000000075549f01000000004e386a010000000111c5730100000000eaa93e010000000075549f01000000004e386a01000000004e386a01000000000000000,0x6800060308041000081c29a4471800011000,9⟩,
  ⟨⟨[0,0,1,1,7,7,9,31],⟨[0,1],[2]⟩⟩,[(31790,.vote 1 2),(27500,.vote 2 3),(10107,.vote 4 5),(5163,.vote 5 6),(6748,.vote 6 7),(3223,.both 5 6),(6005,.both 6 7),(9465,.late 2 8)],0x100000009842223010000000875566801000000076c2e27a1000000076d51b6b100000008175a64b100000007dc83755100000006b988cc91000000071969695100000005422c2d5100000004efaf8cc10000000360c317d100000002c1950791000000031706a3f10000000284793fc100000004c9e1ee7100000003dcf7c0d1000000034b7a6c7100000003248b0981000000020e84a8e100000001359a101100000000df3cf0210000000251f8bc6100000000c5ff5f8100000000c5f9fd61000000000000000,0x40880000000002000100000,6⟩,
  ⟨⟨[0,0,1,1,7,7,9,31],⟨[0,1,2],[3]⟩⟩,[(35949,.vote 1 2),(34790,.vote 2 3),(6478,.vote 4 5),(4915,.vote 6 7),(3081,.both 5 6),(5740,.both 6 7),(9047,.late 3 8)],0x100000007be7c20c10000000570bab6010000000623f64ba1000000061458aba100000005dc1a4d2100000004c5f959e1000000052198af9100000004af7ee97100000003ee8c94b1000000033a8710d100000002a26362e100000002f40de7510000000267fc3d210000000493ca696100000003b154ab01000000032644316100000003010c275100000001f7474c210000000127e996c100000000d55e698100000001d9208cf100000000bd3f6a2100000000bd4106a1000000000000000,0x80800000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,9,31],⟨[0,1,2,3],[]⟩⟩,[(1947,.height 5),(1947,.height 6),(1947,.height 7),(71631,.vote 1 2),(15998,.vote 2 3),(3546,.vote 4 5),(2982,.vote 6 7)],0x1000000042260d30100000003a066e601000000040686b281000000037b441001000000037b44100100000002f0016d8100000002c195e201000000022d0a8a0100000001f55649010000000185edc70100000001bda20801000000014e398601000000030bdb8e01000000022d0a8a01000000022d0a8a0100000001bda20801000000011685450100000000a71cc301000000006f6882010000000116854501000000006f688201000000006f688201000000000000000,0xc01200018060000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,0,1,1,7,7,9,39],⟨[0,1],[]⟩⟩,[(1880,.height 6),(6902,.height 7),(44716,.vote 1 2),(7181,.vote 3 4),(35235,.vote 4 5),(2581,.vote 5 6),(1504,.nested 4 5)],0x100000008bd01570100000007c1c00d0100000007c1c00d01000000071f54760100000007fa5008010000000603cd74010000000603cd740100000005134e1201000000033d113601000000030747ae01000000041061e401000000036f054c010000000297df2c01000000026215a40100000005e070b80100000004558134010000000455813401000000039acb5a0100000001fa580601000000026215a401000000018aef840100000001ae4c4001000000010cefa80100000000a15c9801000000006b931001000000006b931001000000000000000,0xe001daeecd238006000000000001c0cbaa000000000000f01da7bb5b54e0000000209000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,9,47],⟨[0,1],[]⟩⟩,[(4,.height 6),(7808,.height 7),(42697,.vote 1 2),(8028,.vote 3 4),(38453,.vote 4 5),(3005,.vote 6 7),(3,.nested 4 5)],0x1000000084dc1b9c1000000076e40edc1000000076e40edc100000006fb63694100000007daa24a41000000061be47201000000061be47201000000053c750b21000000046aff28010000000389356601000000038fdd800100000002b0413cc1000000038f38b48100000002afb7e88100000006faf58c41000000053c2e8c41000000053c2e8c41000000045cd08a81000000029dfe8e0100000001bf34dd0100000001bec7000100000000008de82100000000003a9801000000000036ee81000000000000000,0x3800d3b4d23800c0000000000060658400000000001c0daedad51c000000008000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,9,55],⟨[0,1],[2]⟩⟩,[(30567,.vote 1 2),(43891,.vote 4 5),(7977,.vote 5 6),(2080,.successor 1),(6703,.late 2 7),(8783,.late 2 8)],0x10000000d6eb12d010000000bef24b3010000000bef23e1c10000000a6f9839010000000bfc99b8f10000000adcf163010000000adcefc08100000009afd1fc0100000007707f450100000006b0b9080100000007707f450100000005d8b24c0100000005b1060c010000000453a5210100000006b0b836c100000005312c8e0100000005312bbcc1000000047166510100000002f1d9d70100000002f1d9d70100000001f6913a01000000023f52b701000000017f8c7a01000000000000000,0x40100000001801c0000000000e0000000000000010000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,9,55],⟨[0,1,2],[3]⟩⟩,[(54804,.vote 1 2),(4357,.vote 3 4),(28550,.vote 4 5),(5351,.vote 6 7),(3,.wait 3 4 3),(49,.both 6 7),(6885,.late 3 8)],0x1000000066131140100000005d4153d8100000005db0dc3b1000000065f46d741000000055d5c1f4100000004e1e3c391000000049920c3d1000000041f1b01c1000000036aded8310000000499a5c6e1000000036aab9331000000035a221af100000002d29bd91100000005b27a82f10000000495529dd1000000042b7dbcf100000003d1d43ad1000000024ad774d1000000024aab82d100000001875d79a100000000047f1b1100000000030287a1000000000000000,0x8108000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,9,55],⟨[0,1,2,3],[]⟩⟩,[(2581,.height 6),(2581,.height 7),(63196,.vote 1 2),(11475,.vote 2 3),(6214,.vote 3 4),(12218,.vote 4 5),(1734,.vote 5 6)],0x1000000040af24a0100000003c11a7b0100000003e6066281000000037742ac01000000037742ac0100000003087ef5810000000298964701000000021de59601000000029896470100000001ec49640100000001ec4964010000000171370b01000000024ebe780100000001bb0eda0100000001bb0eda010000000171370b0100000000dd876d0100000000dd876d010000000093af9e0100000000dd876d010000000093af9e01000000000000000,0x8000080b00631880c003000000,9⟩,
  ⟨⟨[0,0,1,1,7,7,9,63],⟨[0,1],[2]⟩⟩,[(40395,.vote 1 2),(46214,.vote 4 5),(197,.wait 6 7 6),(13194,.late 2 8)],0x10000000bd8fd5fd10000000a5f81a1d1000000097437a0e100000008e605e3d10000000b119dee0100000008e866ed01000000081d97c341000000076e63d7a100000005f30e67d1000000047a5dace100000005f30e67d1000000047a5dace100000004794efe2100000003005a97810000000ad3f7ce4100000008b7153a0100000007ec46104100000007433c5b01000000045b8a9d01000000045b8a9d0100000002e7b1be01000000000c546cc1000000000000000,0xc0000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,9,63],⟨[0,1,2],[3]⟩⟩,[(63488,.vote 1 2),(27213,.vote 4 5),(963,.vote 6 7),(53,.wait 6 7 6),(8283,.late 3 8)],0x100000006d10900d1000000063cd997f100000005e40e7fd1000000073f9e17a100000005e4b25a0100000005656042e100000004f7936fa1000000040a197dd1000000031d559ae1000000040a197dd1000000031d559ae1000000031d0cc821000000023036b08100000006dc6078e10000000584c5ec01000000050573d4e100000004994f9a0100000002c262f60100000002c262f60100000001d6eca40100000000035130c1000000000000000,0x3000000000000002,6⟩,
  ⟨⟨[0,0,1,1,7,7,9,63],⟨[0,1,2,3],[]⟩⟩,[(31,.height 6),(3110,.height 7),(75139,.vote 1 2),(17353,.vote 2 3),(4368,.vote 6 7)],0x100000002c57b05d1000000027181650100000002ca0a3081000000025299c601000000025299c601000000020779d701000000021887130100000001bea9b401000000021887130100000001bea9b40100000001bf8cc1010000000165af6201000000026ed83e0100000001bce39a0100000001bce39a010000000163e94801000000010aeef601000000010aeef60100000000b1f4a4010000000001c61a01000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,9,73],⟨[0,1],[]⟩⟩,[(26157,.height 7),(10527,.vote 4 5),(10759,.vote 4 6),(243,.vote 5 6),(7557,.successor 3),(10076,.nested 4 5),(21119,.both 5 6),(13562,.successor 6)],0x1000000180c2e4bf100000015f807d3f100000015f807d3f100000012a7f1d12100000018544ad611000000148fb851e1000000148fb851e1000000113fa080e10000000b42c9b29100000009703f6f010000000b42c6163100000009da72f7c100000005a163f23100000004390d376100000013dfa5596100000010c4a34fb100000010c4a34fb10000000e137e60f10000000709bf30710000000709baad0100000002d0b112010000000cb61015910000000a59d7e8910000000a59d7e89100000008721a6ec100000002d0b4ae6100000002d0b11201000000000000000,0x48200,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,0,1,1,7,7,9,75],⟨[0,1],[]⟩⟩,[(26162,.height 7),(10523,.vote 4 5),(10845,.vote 4 6),(146,.vote 5 6),(7558,.successor 3),(10078,.nested 4 5),(21123,.both 5 6),(13564,.successor 6)],0x1000000180d0d935100000015f8c9cf5100000015f8c9cf5100000012a88dab4100000018553708f10000001490766b810000001490766b8100000011403652010000000b434cab51000000096b2971010000000b434c137100000009daf0c4c100000005a1a80471000000043944cae100000014c9db2b9100000010c57f9bf100000011647a8f810000000e14371871000000070a202011000000070a1f624100000002d0dd04010000000a5a5737d100000008728242c100000002d0d648e100000002d0d5b101000000000000000,0x48200,4⟩,
  ⟨⟨[0,0,1,1,7,7,9,77],⟨[0,1],[]⟩⟩,[(26170,.height 7),(10517,.vote 4 5),(10860,.vote 4 6),(111,.vote 5 6),(7561,.successor 3),(10081,.nested 4 5),(21130,.both 5 6),(13569,.successor 6)],0x1000000180e911bf100000015fa28b8f100000015fa28b8f100000012a9a546d10000001856b3e1b10000001491a641910000001491a6419100000011412268510000000b4433b3610000000969e54d010000000b4427e8a100000009dba4a30100000005a212532100000004398e3f4100000014cb7f9e210000001165db76a100000010c6d704210000000e15580481000000070aa9b851000000070a9afae100000002d108f6010000000a5b3c6b2100000008733d740100000002d1186a4100000002d10c9f81000000000000000,0x48200,4⟩,
  ⟨⟨[0,0,1,1,7,7,9,79],⟨[0,1],[]⟩⟩,[(26128,.height 7),(10547,.vote 4 5),(10926,.vote 4 6),(143,.vote 5 6),(7549,.successor 3),(10065,.nested 4 5),(21096,.both 5 6),(13547,.successor 6)],0x10000001806b875e100000015f32bcce100000015f32bcce100000012a4044321000000184ea801e1000000148b298b61000000148b298b61000000113c0542210000000b3f94dc810000000967d5ff010000000b3f90610100000009d794a081000000059fc4bb810000000437cf7c010000001522362721000000115eb47021000000115eb470210000000e0f8ce6610000000707c429410000000707be8ee100000002cfe3fe01000000086fbfed8100000002cfec230100000002cfe7a781000000000000000,0x48200,4⟩,
  ⟨⟨[0,0,1,1,7,7,9,95],⟨[0,1],[]⟩⟩,[(22729,.height 7),(22334,.vote 4 5),(28442,.vote 5 6),(4741,.successor 3),(13248,.both 5 6),(8507,.successor 6)],0x100000017d09ec40100000015cdfab80100000015cdfab80100000012d7ea3a010000001748ca12010000001436e719010000001436e719010000001140dfec010000000cb71b03010000000b201a060100000007f26cc601000000065b7cdd81000000065b8ad70100000004c49c7c0100000012bf1b22010000000fad2ed8010000000fad2ed8010000000cb71e5a0100000007f274370100000004c4af1e01000000032dca1401000000032dc61801000000000000000,0x120000000,4⟩,
  ⟨⟨[0,0,1,1,7,7,9,111],⟨[0,1],[]⟩⟩,[(25906,.height 7),(13556,.vote 4 5),(38333,.vote 5 6),(14803,.nested 4 5),(7402,.successor 5)],0x1000000193ad686410000001655a950410000001655a9504100000014ae23128100000017296f2e41000000144441f841000000144441f841000000129cbbba810000000c687ab6010000000a57135e01000000108b3716810000000dc95621c100000008459d600100000006343608010000001306a07e41000000102173484100000010217348410000000e79ed0a81000000063444ae010000000a570024210000000422ceb0010000000422cb0681000000000000000,0x241100000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,9,127],⟨[0,1],[]⟩⟩,[(23189,.height 7),(26242,.vote 4 5),(9528,.vote 4 6),(41041,.vote 5 6)],0x100000019ea6d16010000001752fbc7010000001752fbc70100000014bb8a78010000001752fbc70100000014bb8a780100000014bb8a780100000012241929010000000f8ca7da010000000cf5368b010000000e05cfb3010000000bf6aaf8010000000a5dc53c0100000007c653ed0100000012241929010000000f8ca7da010000000f8ca7da010000000cf5368b0100000007c653ed0100000007c653ed01000000052ee29e01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,11,2],⟨[0,1],[]⟩⟩,[(10169,.height 7),(16326,.vote 4 5),(20180,.vote 5 6),(46370,.vote 6 7),(93,.successor 3),(1202,.nested 4 5),(2519,.both 5 6),(3142,.nested 6 7)],0x10000000ba4e351c10000000a6e2351410000000a4130f841000000093ff5fdf10000000a709c32910000000979fd35e1000000094272c181000000084bd622e100000006ac076a9100000005b7f41021000000059afa96b1000000047bf71961000000046e121e31000000037a0b4461000000035e482f910000000338f60eb1000000023dfec4c1000000023e09200100000001921692010000000301672ec10000000293b27741000000022e906cf1000000026897a4e100000002037bdae1000000012cb86b910000000101b05a21000000011e71114100000000d6cd41310000000080d9b1310000000055de2061000000013c0e33910000000101e179c10000000055f419610000000055f94701000000000000000,0xe810900018010000000020000000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,3],⟨[0,1],[]⟩⟩,[(9313,.height 7),(16422,.vote 4 5),(20958,.vote 5 6),(48623,.vote 6 7),(62,.successor 3),(809,.nested 4 5),(1696,.both 5 6),(2117,.nested 6 7)],0x10000000ac0d6400100000009c74e3ec100000009a9058f4100000008b54baec100000009c930606100000008dc940e0100000008b7295a8100000007ca8cb001000000066bdd3bc1000000058114a1010000000526d25481000000041f118001000000045c4c0441000000037179cd8100000002d19d0ac100000002bd262901000000020f888401000000020f7c9f01000000019bc2280100000001bc8376c1000000017861fac1000000019faa5a01000000015b84100100000000cab5afc100000000adce290100000000c102b4010000000090c767410000000056e6a0410000000039f57d8100000000d4cf22c100000000ada397810000000039e32e010000000039dd3b81000000000000000,0x2f6830450c00c00480100100010000001000000400000000200000000002000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,11,5],⟨[0,1],[]⟩⟩,[(7418,.height 7),(30705,.vote 1 2),(12171,.vote 4 5),(15312,.vote 5 6),(29763,.vote 6 7),(139,.successor 3),(719,.nested 4 5),(1507,.both 5 6),(2267,.both 6 7)],0x10000000842f009710000000772af0c71000000077c37d65100000006a78e1d1100000008613a41c100000006c0b847c100000006ba61c0e100000005f59bd20100000004dcfb7fd1000000042b12280100000003f9d4a8d1000000032e3da0010000000345d62b110000000293f5c68100000002e2d267e1000000023169f181000000019721e1a100000001972174e1000000013046e3e1000000018ad562f1000000014e4f1ba1000000016122bf71000000013480428100000000b4036241000000009a3d7c6100000000ab6d064100000000808a9911000000004d24f161000000003367fec1000000009a48464100000000336d7ee100000000336d4881000000000000000,0x7be39937326490f4800c40400c70000800000001d9e64c300008080040002000001f73373266490e2003004c03000180000e000000000,9⟩,
  ⟨⟨[0,0,1,1,7,5,15],⟨[0],[1]⟩⟩,[(15426,.vote 1 2),(7979,.vote 3 4),(33226,.vote 4 5),(28286,.vote 5 6),(909,.nested 4 5),(1905,.both 5 6),(12268,.late 1 7)],0x10000000d3b6f08410000000bfefb91f10000000b5c915a710000000b7515e5c10000000a77a476110000000bdc718441000000091e767c4100000009337a616100000007cdfc6fa1000000060f72cb7100000004f2fa78e1000000056901e551000000042002df91000000042002df9100000002db055ea1000000037d7827d10000000258fccba100000000c3060cc1000000004100e1a10000000041044981000000000000000,0x1a6000000034c00120024000010000,6⟩,
  ⟨⟨[0,0,1,1,7,5,23,1],⟨[0],[]⟩⟩,[(10132,.height 7),(55659,.vote 1 2),(11439,.vote 3 4),(9552,.vote 5 6),(4064,.vote 6 7),(97,.wait 3 4 3),(97,.wait 5 6 5),(8959,.nested 6 7)],0x10000000bedf4f1310000000ac1eba0c100000009e061b3e100000009dbee0c21000000087f858ae10000000a872f43c100000007c8d15b41000000079d816b810000000669e50ae100000005789f697100000005635fc95100000008766a4641000000071a01c50100000005b7871601000000045b1e94c10000000313b30fc100000003017c8681000000005e706be1000000004f42f981000000004f42f98100000000431e9e010000000a9e5bdb3100000008b257ece100000008ade4452100000007730b12e10000000959257cc100000006dde6324100000006b296428100000005a08930e100000004cac0b0b100000004bb933e510000000769efce41000000062f169c0100000004ee2b3c0100000003b35209c1000000028763a601000000027b3f4a81000000000f2d72610000000006122dc10000000006122dc1000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,0,1,1,7,5,23,2],⟨[0],[1]⟩⟩,[(45401,.vote 3 4),(6109,.vote 5 6),(3124,.vote 6 7),(110,.wait 3 4 3),(1601,.wait 5 6 5),(21179,.nested 6 7),(22477,.late 1 8)],0x100000014c55ad0c100000017296a1d210000001568a7a0010000001241164651000000124ce72d5100000010d9ec0bc10000000f4fcf4df10000000e0ab5d9710000000c3cb28091000000093c3c33310000000924238d710000000f6ffdfb010000000ee452f9c10000000ac4de0e81000000090a3b3cc100000006386dae010000000623c6448100000000eb4e377100000000da180a3100000000580a9d01000000004a45ac0100000015b60dc121000000141a6e1a010000001123d07d510000000e455fe1810000000b5765ea210000000878a136810000000863f9cd010000000de05f1fc100000008508d0ec1000000059cffdd81000000058f3aec810000000071f8e6c1000000006433f5c10000000006e27881000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,5,23,3],⟨[0],[1]⟩⟩,[(46671,.vote 3 4),(4689,.vote 5 6),(130,.wait 3 4 3),(2136,.wait 5 6 5),(22479,.nested 6 7),(23895,.late 1 8)],0x100000015e0b761c100000017059be2e1000000166a657e8100000013334334610000001332e38741000000118a7745210000000fd0d9e6810000000e9ac042010000000c8de10541000000095fa398410000000943296001000000101f4efa010000000f96d848c10000000b418d0081000000097785c0c100000006880edb01000000066fa618810000000120bb0141000000010c63b48100000000614c0701000000005106300100000014f09f340100000011e1a054c10000000ea819cc010000000b8da402c10000000883d83801000000086b6f75810000000e7b42a0c100000008acf648c100000005dddf8f8100000005cd99b8810000000095f5d1010000000085affa01000000000822eb81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,5,23,5],⟨[0],[1]⟩⟩,[(13005,.vote 6 7),(10309,.wait 1 2 1),(10161,.both 3 4),(4707,.successor 4),(9972,.wait 5 6 5),(20470,.nested 6 7),(31377,.late 1 8)],0x10000001813995e31000000137c1355310000001318fcff610000001bd5e6a22100000016593e4991000000132e0dd4810000000e38bbc5c1000000140dcdb3f10000000f70d587910000001249024a710000000c30a6d881000000140dd97e110000000f70dfa2810000000d7dd23c9100000009c0888d210000000c30af44410000000750657f010000000af891cef10000000618491c41000000061851880100000002701a820100000011ccc487010000000d68e3b7510000000b8570ecf100000008208601910000000af8b2c47100000006186493810000000b857cb7110000000820901c81000000062d82b69100000003a846482100000006186cff410000000270307b010000000618585f4100000002701ffb01000000027026b7a1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,5,23,7],⟨[0],[1]⟩⟩,[(15000,.vote 3 4),(13107,.vote 6 7),(9468,.both 3 4),(4386,.successor 4),(7508,.wait 5 6 5),(19208,.nested 6 7),(29372,.late 1 8),(1952,.slope 5 6)],0x100000015353a4501000000173a4d6a4100000015c95be9810000001254c5a061000000159516cf610000000fe6e586410000000f10dc30010000000dc1965bc10000000e0654da41000000107e4f76c10000000ad057fdc10000000dc19132410000000fe71a8c8100000009265fb0c100000009165961810000000b5befb9e100000006d0c428010000000a39297ec100000005adfd61c100000005adf6ede1000000024596b8010000000c7ebbef61000000073590b24100000009ad8b4ec100000005225f31c100000007f38b0881000000036860958100000005adf6ede1000000024596b80100000005adfb83a100000002459a63010000000245953981000000000000000,0x2000000,5⟩,
  ⟨⟨[0,0,1,1,7,5,23,9],⟨[0],[1]⟩⟩,[(14123,.vote 1 2),(10257,.vote 3 4),(26147,.vote 4 5),(13002,.vote 5 6),(13512,.vote 6 7),(375,.both 1 2),(403,.successor 4),(3695,.both 5 6),(7260,.both 6 7),(11227,.late 1 8)],0x10000000d68a0ab910000000c7930c4210000000bf0131ef10000000c3445ce610000000b1e1f04e10000000c42808fb1000000099e66817100000009d8db17d100000008751b6e8100000005d2b915e100000005ad8f4aa100000006890a0041000000059e6a32b100000004caa263d100000003d85ed8b10000000329c153a100000002e60efae10000000308f70891000000025d9eecd10000000163c1cdc1000000010186e78100000006ba1a96710000000517876fb10000000551fc0611000000046effd08100000002a8fa942100000001c60dad5100000001548d95f100000000e3012be100000000e2f83c61000000000000000,0x1e0000000000038400081f000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,23,11],⟨[0],[1]⟩⟩,[(15273,.vote 1 2),(17666,.vote 3 4),(24223,.vote 4 5),(13591,.vote 5 6),(14181,.vote 6 7),(194,.successor 4),(3106,.both 5 6),(2184,.both 6 7),(4063,.late 1 7),(5518,.late 1 8)],0x10000000b1af72fe10000000a87b164010000000a08d9d8e10000000a19caa261000000091663a6410000000a08d9d8e100000007e49f2ae100000007e87fd92100000006d9ff110100000004dcd7704100000004946b0ec10000000533c66821000000048fc47fa100000003c145c62100000003122a11a100000002a066eac1000000024ecb1c4100000002820efae100000001e86f56510000000122c08c8100000000c7f551010000000460cf3e6100000003ba29cd01000000023c8b1bc1000000011e44c72100000000bee07a4100000000beca2741000000000000000,0x20000100011000000000100008000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,0,1,1,7,5,23,13],⟨[0],[1]⟩⟩,[(21336,.vote 1 2),(21600,.vote 3 4),(16148,.vote 4 5),(8068,.vote 5 6),(15703,.vote 6 7),(140,.both 1 2),(151,.successor 4),(4101,.both 5 6),(8352,.late 1 7),(4402,.late 1 8)],0x10000000e79c5c7910000000daa636af10000000d05d6d3710000000d4860b7b10000000bce9ec8a10000000d0e7056f10000000a3378b3f10000000a54bda61100000008daf150810000000665350e6100000005e743d86100000006e317ee1100000005e74a4f1100000004eb5d7c9100000003ef857711000000037190082100000002f39ed2210000000347a6b6310000000275bdcf210000000179d3a20100000000fbe26c0100000005e742c01100000004eb67a08100000002f39c946100000001f7b638910000000179cf691100000000fbd9fa2100000000fbe8a021000000000000000,0x6210800211001000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,23,15],⟨[0],[1]⟩⟩,[(16611,.vote 1 2),(18340,.vote 3 4),(25891,.vote 4 5),(13689,.vote 5 6),(10854,.vote 6 7),(130,.successor 4),(3524,.both 5 6),(7178,.late 1 7),(3783,.late 1 8)],0x10000000c7780a4c10000000bcf0477610000000b3de7e1c10000000b5b8c2ec10000000a25b2ca810000000b3de7e1c100000008cab65bc100000008d9888241000000079c3ed201000000057f065e810000000512cad98100000005dc8567410000000512e7a2410000000432f8f9410000000361eae84100000002f5a0d781000000028965528100000002d18d1ac1000000021d29daa10000000144b28f0100000000d8770a01000000043a62aa01000000028965bb810000000144c14f4100000000d8773e8100000000d8773e81000000000000000,0x2000040000000010000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,23,23],⟨[0],[1]⟩⟩,[(30167,.vote 1 2),(7002,.vote 3 4),(7002,.vote 6 7),(5103,.both 1 2),(7502,.wait 3 4 3),(2916,.successor 4),(7643,.both 5 6),(12230,.nested 6 7),(20435,.late 1 8)],0x10000000f6b257f610000000ce0de1d110000000c83312ca10000000edc8601d10000000c833da4e10000000be71dd88100000008d82935c10000000ae828f21100000008d82dbf510000000cc7117fe1000000085af949f10000000ae83686b100000008d83b53f100000006aa869dd1000000052d25bf71000000085b0a43b100000004d9b2e8e10000000840c2c7910000000495b7b0510000000495c8aa2100000001d57e6e010000000840de79e10000000495cec4f10000000495dfbeb100000001d590e4e10000000495c4477100000001d57aebe100000001d5888081000000000000000,0x1000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,23,31],⟨[0],[1]⟩⟩,[(32853,.vote 1 2),(25502,.vote 3 4),(3654,.vote 5 6),(20543,.vote 6 7),(2817,.both 5 6),(5635,.late 1 7),(8996,.late 1 8)],0x10000000f2857e8610000000d37ccaff10000000c7619e2910000000c1efc0fd10000000accfbbdd10000000d85bf43610000000a408df9610000000a0d3b731100000008a3e1ce310000000855be629100000007545db69100000009f4afbdd100000008a2af6bd10000000750af19d100000005feaec7d100000005b3fb9ba100000004b29aefa100000004b3463271000000035bbdae0100000003042204010000000202c1580100000002073a18e100000000ad183fa100000000ad0999a1000000000000000,0x102060001082000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,23,37],⟨[0],[1]⟩⟩,[(18863,.vote 4 5),(7102,.wait 1 2 1),(15992,.both 3 4),(11854,.nested 4 5),(5927,.successor 5),(17168,.late 1 7),(23095,.late 1 8)],0x10000001dfddda6610000001a19abfae100000018f173cd0100000020d61c1df10000001a38cf3a8100000016405035610000001144b5040100000016944dab810000001144ad0c01000000151af14bc10000000cca8940010000001ab5617b81000000151b12b1c1000000117cb9b0b10000000cca98d601000000114492c4810000000997e6f0010000000cca7c548100000005c18a90010000000997dc2bc100000003d65c6001000000117caa9df10000000cca8bea8100000009260a5b8100000005c197ec010000000997dc2bc100000003d65c600100000003d653c301000000000000000,0x4000000,5⟩,
  ⟨⟨[0,0,1,1,7,5,23,39],⟨[0],[1]⟩⟩,[(26595,.vote 4 5),(15856,.both 3 4),(11753,.nested 4 5),(5876,.successor 5),(17022,.late 1 7),(22898,.late 1 8)],0x10000001f0f5f70210000001dcff633c10000001be0ceb0c10000001e9e9734e100000019ff88e8c100000015e0724a2100000012b1e18ac100000014aa3c8841000000111eeccc8100000014ecda0d810000000cae9f410100000019b1f9f68100000014ed171041000000103a12c8810000000caebbb9c1000000111efad50100000009830442010000000cae926c0100000005b4f3e8010000000982f9908100000003ce01b4010000000caeaee4c100000005b50c4f810000000982f9908100000003ce01b40100000003cdf92601000000000000000,0x80000000,5⟩,
  ⟨⟨[0,0,1,1,7,5,23,45],⟨[0],[1]⟩⟩,[(49445,.vote 4 5),(7890,.wait 1 2 1),(8484,.late 1 7),(25615,.late 1 8),(8566,.slope 6 7)],0x10000001ae1f0676100000015fba746e10000001519f4640100000018cb3dc781000000130dd8070100000018fa29cc6100000013322dc90100000016e3772c810000001126116c010000000e448db6010000000a74f92d01000000126e7dee410000000c5cc71b010000000dd22952e1000000088d3292010000000a74f92d0100000006a564a401000000079f1a6c0100000005b753d10100000005b753d10100000003cf8d3601000000098d08ef8100000005b769ca0100000003cf9bdc01000000000000000,0x40000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,23,47],⟨[0],[1]⟩⟩,[(47892,.vote 4 5),(7704,.wait 1 2 1),(5542,.late 1 7),(27755,.late 1 8),(11107,.slope 6 7)],0x10000001a4012c781000000157753f1a1000000149aecdc010000001835ed7601000000129b1de90100000017c3ecc681000000121ec6db0100000015b9c77501000000101ef7e8010000000c6655650100000008adb2e201000000109d629c810000000a8a07cd010000000c6c34d70100000006d1654a0100000008adb2e20100000004f5105f0100000007713660010000000594e8c8010000000594e8c80100000003b89b30010000000594fec10100000003b8a9d601000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,5,23,55],⟨[0],[1]⟩⟩,[(9768,.vote 3 4),(33052,.vote 4 5),(1760,.both 1 2),(17386,.wait 3 4 3),(19017,.late 1 7),(19017,.late 1 8)],0x10000001cda53ce810000001b427a610100000019afa988810000001b427e8881000000181b87b88100000013ede28501000000112f546b0100000011f8beeb010000000f3de447010000001760dfcf610000000e2b347401000000170255328100000013db5e62810000000db89595010000000afdbaf1010000001320b5c4410000000aa06757010000000e2b30354100000006603e01010000000aa063cd6100000004402956010000000aa063cd6100000004402956010000000440268181000000000000000,0x4000020000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,0,1,1,7,5,23,63],⟨[0],[1]⟩⟩,[(33695,.vote 1 2),(22576,.vote 4 5),(7034,.wait 1 2 1),(5565,.wait 3 4 3),(14472,.late 1 7),(15929,.late 1 8),(729,.slope 6 7)],0x100000019113eb05100000014d290fd51000000141844e81100000017cc5764c100000012b5b95e2100000014f27d34810000000f3f9bbb01000000128a56d4810000000e0b888b010000000fde6f26f10000000b307e8c01000000143fad5ef10000000f32d047410000000ef075da810000000a71a791010000000cc6d85fe1000000084a4e8c01000000087ee0be710000000518a060010000000674ed5ec10000000365c040010000000365cee601000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,5,23,87],⟨[0],[1]⟩⟩,[(10566,.vote 3 4),(9036,.both 1 2),(15783,.wait 3 4 3),(7411,.successor 4),(15783,.wait 5 6 5),(41420,.late 1 8)],0x10000001f90a625910000001ada66c10100000019f5ecd6610000001d2b3d746100000019f5d1c9a1000000171baa2961000000123e2eeca100000015320edc41000000123e2166410000001875d772a100000010a2a87c4100000015320edc41000000123e2166410000000cf756ac810000000a8665a00100000010a2a87c4100000008b3ef9001000000197692ecc100000010655dfa5100000010655dfa51000000094212480100000009a58e40a100000003dbd2804100000003dbd28041000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,5,23,95],⟨[0],[1]⟩⟩,[(1091,.vote 1 2),(41197,.vote 3 4),(7151,.wait 1 2 1),(16343,.wait 5 6 5),(34218,.late 1 8)],0x10000001d2d99bdd100000017d6cdadc100000016de62e2810000001a6c7e88c100000014ce056d5100000019bc2941e100000013dcd68e2100000016fd7a332100000011cee53f4100000012b8af19c10000000fc0e7bb6100000011fee359d10000000dd0062b010000000d902e604100000009d13559010000000abaff338100000007d1ccf0010000001403eb0c610000000e8e0d24510000000b78f45a0100000007a5f83c0100000003fedf1441000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,5,23,119],⟨[0],[1]⟩⟩,[(1921,.vote 3 4),(32693,.gap 3 5),(65386,.late 1 8)],0x10000002f7f9ae3010000002f39e3d4410000002bd84034010000002bd84034010000002830e5850100000020e23027010000001d3ad578010000001d3ad5780100000019937ac90100000022b5dd7e81000000141872c28100000039627459010000002ffb43fdc100000024898ad6010000001d3ad5780100000025c153bb0100000015ec201a010000001d3ad578010000000e9d6abc010000001b672820810000000e9d6abc01000000074eb55e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,5,23,127],⟨[0],[1]⟩⟩,[(45311,.vote 3 4),(5790,.successor 0),(5790,.gap 3 5),(43109,.late 1 8)],0x100000026d4a7210100000026d49f982100000022a8f29c01000000244714ad010000001fc88c8b010000001eac9270b10000001a518992010000001aa45d2f010000001625d50d010000001816cabb0100000011a74ceb010000002304d0ad010000001e3374ee010000001816cabb0100000013456efc0100000014e3910d010000000e74133d0100000013456efc010000000d28c4c9010000000fbf61b10100000009a2b77e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,5,31,1],⟨[0],[]⟩⟩,[(14827,.height 7),(65678,.vote 1 2),(890,.vote 6 7),(4829,.wait 5 6 5),(13775,.nested 6 7)],0x10000000f9398c8a10000000cc3d041e10000000b7e22d8210000000b5533f0c10000000977593ec10000000da0e909c1000000098b7319410000000977593ec1000000078dadb561000000078dadb561000000058678119100000007bf0dbe41000000063e7b6d01000000063e7b6d0100000004bde91bc100000004bde91bc1000000033d56ca8100000001a6a0c6c1000000003c3228010000000e669e00a10000000a8d5a38210000000a646b50c100000008a4a9b2c10000000c920755c100000008b8c38d4100000008a4a9b2c100000006d9173d6100000006d9173d6100000004effaad9100000006ec5e32410000000589e4f5010000000589e4f50100000004276bb7c100000004276bb7c100000002c4f27a81000000012e3c76c1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,5,31,2],⟨[0],[1]⟩⟩,[(38270,.vote 6 7),(7537,.wait 5 6 5),(18994,.nested 6 7),(31219,.late 1 8),(3980,.slope 5 6)],0x100000019b3f870e10000001a72ba5901000000184d911aa1000000164b03a9c1000000144778467100000016e8fa8811000000148149edc10000001315cb681100000010907a192100000010907a19210000000c8ce412710000000f283214010000000da9a864010000000c99f249010000000aee1f94810000000aee1f9481000000083296c50100000006d4ba05b100000002bb8526010000000e26e32e010000000d5f7c82a10000000ab72641710000000af0f7e8c1000000085deaa721000000085deaa72100000005b8173371000000057718f201000000041952b581000000041952b58100000002bb8c790100000002bb7611c1000000000000000,0xc000000000,5⟩,
  ⟨⟨[0,0,1,1,7,5,31,3],⟨[0],[1]⟩⟩,[(55392,.vote 1 2),(413,.vote 6 7),(5375,.wait 5 6 5),(19241,.nested 6 7),(19580,.late 1 8)],0x10000001350ac1ee10000000fa68650510000000f2cede1910000000da3b726810000000c7aaf1c8100000010dbac41810000000c7b4bd9810000000b4508a25100000009cfe902e100000009cfe902e10000000707accc0100000009726ea7010000000893853901000000078046938100000006737d5f4100000006737d5f4100000004537585810000000177345e41000000001365d2010000000edf5699910000000c36cabd810000000c2db49181000000098c04a3e1000000098c04a3e100000006cd7b5601000000085953c3010000000642fed2410000000642fed241000000042ca9e181000000015068ba41000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,5,31,5],⟨[0],[1]⟩⟩,[(17560,.vote 6 7),(10700,.wait 1 2 1),(8343,.wait 5 6 5),(22074,.nested 6 7),(36261,.late 1 8),(5062,.slope 5 6)],0x10000001faa0389e100000018b4ceef010000001806e1bce10000001f0ed1fb810000001778f7a4d10000001b58e53a610000001418f191410000001a6a5e047100000013240acae100000013240acae10000000e70f2949100000016141854010000000fdafd90010000001278ade5010000000caf3084810000000caf308481000000098363790100000007ed81f4d1000000032bc9620100000012553d1e110000000c5fb6cdd10000000f511d2d7100000009a0aea4e100000009a0aea4e100000006837b1f910000000afad77d010000000657a16a0100000008f551bf0100000004c1b90f8100000004c1b90f81000000032bd0b501000000032bd1c841000000000000000,0x4000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,0,1,1,7,5,31,7],⟨[0],[1]⟩⟩,[(25781,.vote 6 7),(10590,.both 1 2),(7877,.wait 5 6 5),(19578,.nested 6 7),(32184,.late 1 8),(3990,.slope 5 6)],0x10000001bf439534100000015bbd1a7210000001556fd50810000001a8312b7e100000014ed4c57310000001830eee9a100000011e03d0181000000168e0a5921000000111a0b73a1000000111a0b73a10000000cf92c43310000001298083fe10000000e168c5e010000000f88fc5fc10000000b453dd3810000000b453dd3810000000873ef4901000000070b4afdf100000002d15234010000000b10aca13100000008a614d7a100000008a614d7a100000005eddec13100000005a295c2010000000439f051810000000439f0518100000002d14ae10100000002d15030c1000000000000000,0x400000,5⟩,
  ⟨⟨[0,0,1,1,7,5,31,9],⟨[0],[1]⟩⟩,[(18501,.vote 1 2),(19932,.vote 6 7),(9017,.both 1 2),(7471,.wait 5 6 5),(16169,.nested 6 7),(26626,.late 1 8),(2285,.slope 5 6)],0x1000000178a1fdef100000011964942a1000000114aba15b100000015d27f90510000001033fb2a11000000170274f5210000000fdbc2866100000013ef96b3310000000e606aef210000000d529183610000000b0c31e1310000000f311e9d910000000a8e727a210000000dd9737da100000009594464410000000871f7bec10000000702f67f8100000005d7debed100000002565ab6010000000c7ddcc22100000007ad8509610000000bc1593631000000075d5acd2100000005344f1a3100000006d6635ba10000000381619d4100000002564113810000000256577c41000000000000000,0x10080000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,31,11],⟨[0],[1]⟩⟩,[(37237,.vote 1 2),(3125,.vote 4 5),(18705,.vote 6 7),(7353,.wait 5 6 5),(12595,.nested 6 7),(20812,.late 1 8),(174,.slope 5 6)],0x10000001482c936c100000010ef7122410000000fdbe9eec10000000f8c46c6010000000d5c6cd121000000133387e6410000000e8ca89e410000000db641b8310000000bf2de70e10000000ac7429ca100000009226b285100000009d8c254c1000000084da86561000000087ab376810000000758b359c100000006a4871541000000058286f88100000004976e3e3100000001d62e3601000000081f06e141000000067053cee1000000048af7a15100000002c13fd2c100000001d62a8c8100000001d629fbc1000000000000000,0x80100000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,31,13],⟨[0],[1]⟩⟩,[(21421,.vote 1 2),(19037,.vote 6 7),(8718,.both 1 2),(7437,.wait 5 6 5),(15638,.nested 6 7),(25761,.late 1 8),(1988,.slope 5 6)],0x100000016b2e43da100000010f0cba66100000010a7813221000000152412aaa10000000fb7f25801000000149013a8010000000e84b09c810000001353f904010000000df5a781a10000000cf0aac3210000000ac1f4a5310000000eb4985ae10000000a3886eec10000000d67ab6ac1000000090ced8b81000000082d397a8100000006c9b3130100000005a813d5f100000002433e22010000000b689f8d01000000072bed1ba10000000519d95031000000069df104c10000000364d23681000000024336cf0100000002433822c1000000000000000,0x40040040000,6⟩,
  ⟨⟨[0,0,1,1,7,5,31,15],⟨[0],[1]⟩⟩,[(36895,.vote 1 2),(4304,.vote 4 5),(17453,.vote 6 7),(7595,.wait 5 6 5),(12723,.nested 6 7),(21030,.late 1 8)],0x100000014cd2d795100000011303edf110000001019d4d5510000000ff1fdd3010000000dad92abe100000012db6b02410000000e28125e410000000e14a047510000000c3dc869210000000aee4e73e10000000948ce6bb100000009f4e47ac1000000086558d9610000000892d91a81000000076d78bbc100000006b777b741000000059217588100000004a45af39100000001db54920100000006abcab32100000004a47afeb100000002c9254ec100000001db6e348100000001db5a9741000000000000000,0x10040040000,6⟩,
  ⟨⟨[0,0,1,1,7,5,31,23],⟨[0],[1]⟩⟩,[(34423,.vote 1 2),(24449,.vote 3 4),(1115,.vote 5 6),(14140,.vote 6 7),(4355,.wait 5 6 5),(7295,.nested 6 7),(14223,.late 1 8)],0x10000000e280502410000000c0d9e7e210000000b515277c10000000acd97ecd100000009b34488d10000000c9118a54100000009633feb4100000009312b040100000007d8037de10000000851c3182100000006b859d531000000085e8e434100000007443adf410000000629e77b41000000050f9417410000000577ef2dc100000004296e3e8100000003443dbd91000000018c6c600100000003ac7df82100000002d94ae5310000000198e03dc10000000110957e81000000011091d141000000000000000,0x40800004104008000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,31,31],⟨[0],[1,2]⟩⟩,[(2595938,.vote 1 2),(444109,.vote 5 6),(1342897,.vote 6 7),(1863,.both 5 6),(2981,.nested 6 7),(177068,.late 1 8),(435143,.late 2 8)],0x1000002b9db84a9a100000284eef99fc10000024b253f4b410000021e3ea872510000020354c3bd310000027e87c330010000020fd17dd1a1000001e5eff36321000001cb69e97151000001cb69e9715100000199dc99a121000001bed9217431000001991e71ec710000017efdb8b8d100000154e83fa87100000154e83fa87100000110cb4aace100000089114b4ac1000000882c6b9401000000015756e52100000000727384e100000000726fdb61000000000000000,0x100840060220080040000800800f011140040002,6⟩,
  ⟨⟨[0,0,1,1,7,5,31,31],⟨[0,2],[1]⟩⟩,[(52308,.vote 1 2),(109,.vote 5 6),(6250,.vote 6 7),(17296,.both 1 2),(8012,.late 1 6),(8012,.late 1 7),(8012,.late 1 8)],0x100000012309ca3010000000c3fc6f70100000015573be2010000000daa05c64100000010663441010000000a755e9501000000125540b9810000000b5aa31f010000000b5aa31f0100000008f8edea810000000f9633310100000008f44068010000000d1aadb2010000000729cd20010000000729cd2001000000055f59d801000000047a20340100000001ca734801000000047ecdb68100000001ca73480100000001ca734801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,5,31,37],⟨[0],[1]⟩⟩,[(52244,.vote 4 5),(23878,.late 1 7),(23878,.late 1 8)],0x10000002807536e01000000252940c58100000022b1040a0100000022b1040a010000001d5ab4a60100000022b1040a010000001d5ab4a6010000001d5ab4a60100000018046542010000001720ad5c0100000011ca5df801000000180465420100000015593d900100000015593d900100000011ca5df80100000011ca5df8010000000d57c67a01000000080177160100000005564f64010000000d57c67a010000000aac9ec8010000000aac9ec8010000000801771601000000080177160100000005564f6401000000000000000,0x1000000000,5⟩,
  ⟨⟨[0,0,1,1,7,5,31,39],⟨[0],[1]⟩⟩,[(52888,.vote 4 5),(23556,.late 1 7),(23556,.late 1 8)],0x1000000277d23740100000024a8f6f901000000223940dc01000000223940dc010000001cf55e4401000000223940dc010000001cf55e44010000001cf55e440100000017b17bac0100000016d0d5e801000000118cf350010000001a536cf801000000150f8a600100000016d0d5e801000000118cf35001000000118cf350010000000d29b67c0100000007e5d3e4010000000543e298010000000a87c5300100000007e5d3e40100000007e5d3e4010000000543e29801000000000000000,0x1000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,0,1,1,7,5,31,45],⟨[0],[1]⟩⟩,[(41937,.vote 4 5),(10910,.wait 1 2 1),(23576,.late 1 7),(23576,.late 1 8)],0x100000027d9e5b33100000020a0796a010000001f685ef601000000255d5461410000001cfba998010000002289e366a10000001a8b6324010000001fa67ea48100000017b6a20801000000172fbae0010000001190c3e0010000001f3862cf11000000172fbae00100000018bceee0110000001190c3e00100000012719a78010000000d2c92e80100000007e78b580100000005450790010000000d34e42c8100000007e78b58010000000545079001000000000000000,0x100000000,5⟩,
  ⟨⟨[0,0,1,1,7,5,31,47],⟨[0],[1]⟩⟩,[(53951,.vote 4 5),(23024,.late 1 7),(23024,.late 1 8)],0x10000002698d4300100000023d5029c01000000217362900100000021736290010000001c4df0f00100000021736290010000001c4df0f0010000001c4df0f00100000017287f500100000016a4c0c00100000011277ac0010000001ba942bc0100000016a4c0c001000000164cec600100000011277ac00100000012030db0010000000cdd9c100100000007b82a7001000000052571a00100000007b82a7001000000052571a001000000000000000,0x1000000000,5⟩,
  ⟨⟨[0,0,1,1,7,5,31,55],⟨[0],[1]⟩⟩,[(52433,.vote 4 5),(8938,.wait 1 2 1),(19315,.late 1 7),(19315,.late 1 8)],0x100000020a60f3ee10000001abae912c100000019bb35af010000001e9c8796c100000017beac23010000001c4bd9fbe100000015bf3c670100000019ee14e481000000136d75910100000012b541ce010000000e640b3c0100000019ee14e48100000012fef01c01000000159cde52810000000f1c3eff010000000e640b3c010000000acb086d010000000679d1db0100000004513692010000000679d1db010000000451369201000000000000000,0x40000000000,6⟩,
  ⟨⟨[0,0,1,1,7,5,31,63],⟨[0],[1]⟩⟩,[(48217,.vote 4 5),(9020,.both 1 2),(15717,.late 1 7),(23269,.late 1 8),(3776,.slope 6 7)],0x1000000211a8d6e510000001b134c38410000001a24329cc10000001ed87f64c100000017f6b0f5010000001cb0eda2c100000016187f86810000001a20c15681000000139b4af7010000001253b044010000000dd1f0e401000000196f04c6c1000000128d36570100000014b746b8810000000e31d059010000000e31d0590100000009d66a5b01000000068918fd01000000045b65fe01000000045b65fe01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,5,31,95],⟨[0],[1]⟩⟩,[(53291,.vote 1 2),(943,.vote 4 5),(8332,.vote 5 6),(12099,.wait 5 6 5),(25334,.late 1 8)],0x10000001758e70ea100000012feac866100000011af478aa1000000107597f9410000000efaeff04100000015de3f05a100000010349f81a10000000efaeff0410000000d8047e7410000000d2f57b0410000000bb4afa7410000000a3a17ef0100000008bf6fe60100000008bf6fe6010000000744c7dd010000000744c7dd0100000005ca1fd4010000000ac697169100000005a99f840100000002f53fc141000000000000000,0x8,7⟩,
  ⟨⟨[0,0,1,1,7,5,31,127],⟨[0],[1]⟩⟩,[(39481,.vote 1 2),(5288,.successor 0),(10576,.nested 4 5),(5288,.successor 5),(39368,.late 1 8)],0x100000024fde46fa1000000212ee18ca10000001d5fd1afa100000020ddcf8c010000001b199f7e8100000022cdc270010000001a011ac0010000001c0603da01000000167db69c01000000130b2ee0010000000f3c2580010000001c450d8c0100000016bcc04e010000001779dd6401000000123099d8010000000f3c2580010000000b6d1c20010000000b6d1c2001000000079e12c001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,5,37],⟨[0],[1]⟩⟩,[(13718,.gap 3 5),(19174,.nested 4 5),(16446,.successor 5),(10249,.late 1 4),(40413,.late 1 7)],0x1000000221cf8de81000000206914b4c10000001dca5f1301000000249b4df4810000001d76c036c10000001708554351000000127777ef010000001736cea48100000011db62a88100000011db57ac0100000008091aa7010000001d76cd0801000000181b5af18100000011db6519810000000d648ae8c10000000d6481c101000000055b671a0100000011db6519810000000d648ae8c1000000080925a381000000055b6e6d01000000055b671a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,5,39],⟨[0],[1]⟩⟩,[(13386,.gap 3 5),(19248,.nested 4 5),(16317,.successor 5),(10674,.late 1 4),(40376,.late 1 7)],0x1000000225a22d40100000020a19c70410000001dfdc3d00100000024bf6a57010000001d93cfca01000000174c07fe010000001294a9140100000017a9747f0100000011ecf9d50100000011ecf9d50100000008110023010000001f98230ca100000018332c5b0100000012d26f49810000000d71bd34810000000d71bd34810000000560aac2010000000d71cf84010000000560b968010000000560b96801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,5,45],⟨[0],[1]⟩⟩,[(26936,.nested 4 5),(13468,.successor 5),(6228,.late 1 5),(53367,.late 1 7)],0x10000002fdd2915010000002b281d54e100000028132455010000002c971c110100000023ac1962010000002a4b6e1a51000000222116560100000026a50ba1010000001dba0b630100000011d61404010000000d608f030100000026a50ba1010000001dba0b63010000001dba068101000000164b86b5810000000d608f030100000008eb0a02010000000d60790a0100000008eafb5c01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,5,47],⟨[0],[1]⟩⟩,[(26792,.nested 4 5),(13396,.successor 5),(6462,.late 1 5),(53349,.late 1 7)],0x10000002ff76cb7010000002b409a7fe10000002828c571010000002ca68f250100000023b87572010000002aaa6c71210000002234a81a01000000274ad8f1010000001dc4581b0100000011dc420c010000000d65318901000000274ad8f1010000001dc4581b010000001f4159f2810000001653403f810000000d6531890100000008ee21060100000008ee126001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,5,55],⟨[0],[1]⟩⟩,[(21918,.vote 4 5),(26027,.gap 3 5),(52055,.late 1 7)],0x100000022e7eb370100000022b05fdb610000001fff3920010000001fff3920010000001ba23ca38100000017454ecd01000000145ca40901000000145ca409010000001173f9450100000017453663010000000ba2a3bd0100000025d06f87410000001e0eb3c001000000174538d4010000001173ea9f0100000015d0dc1f010000000ba29c6a0100000005d146e201000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,5,63],⟨[0],[1]⟩⟩,[(37332,.vote 4 5),(6635,.successor 0),(6635,.nested 4 5),(49398,.late 1 7)],0x100000028bc58ad610000002845b4cc81000000237e3e7dc10000002558d0f8410000001fa4122a0100000025708b7e610000001fd38736410000002032714ec10000001a7db28081000000143a948d810000000f1434e4010000001f007d554100000018665e212100000018dd02bfc1000000126a6fc081000000108fdd46010000000b0a938401000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,0,1,1,7,7,1],⟨[0],[]⟩⟩,[(7961,.height 6),(29100,.vote 1 2),(3597,.vote 3 4),(18572,.vote 4 5),(35592,.vote 5 6),(1092,.both 3 4),(1748,.nested 4 5),(2336,.nested 5 6)],0x10000000828d49a6100000007c57c278100000006f4b93fc100000006f4b93fc1000000065050af4100000006ffc07141000000055549a341000000055549a341000000048edac6810000000390064f8100000002c6cae401000000028e03b8e100000001c8225f0100000001c80513010000000141dd760100000001df814c61000000019a6facc1000000019a6facc10000000192889f8100000001575bde4100000000eec2864100000000eec2864100000000c942648100000000a7acb82100000000430ff80100000000c958b7810000000043227481000000004313ce81000000000000000,0x3c37ba100001c5ca00001c379a02011000000000000,9⟩,
  ⟨⟨[0,0,1,1,7,7,2],⟨[0],[1]⟩⟩,[(4502,.vote 3 4),(30121,.vote 4 5),(48261,.vote 5 6),(1458,.successor 0),(956,.both 3 4),(1530,.nested 4 5),(2046,.nested 5 6),(11125,.late 1 7)],0x10000000a87f903810000000abe65482100000009a1590c4100000009d2a103c100000009014cd60100000008f8752f0100000007eb78b5c100000007ce3408c100000006c6da8c8100000004f9f92d810000000449cd9901000000032d351a81000000027d023301000000027cf38d010000000207812a01000000012d6f8821000000011423e14100000001609c098100000000d134a2c100000000b0570e810000000092e59421000000003acb450100000000b03a3a81000000003ac08481000000003ab93181000000000000000,0x1c3f61cdcd0000000000000000000b8000000000000900000000,12⟩,
  ⟨⟨[0,0,1,1,7,7,3],⟨[0],[1]⟩⟩,[(3492,.vote 3 4),(31336,.vote 4 5),(41451,.vote 5 6),(1980,.both 3 4),(3168,.nested 4 5),(4234,.nested 5 6),(14340,.late 1 7)],0x10000000d5f5fa4810000000ccbe7ce810000000c3081d4410000000be9d83ac10000000addc6e3410000000accd7e7010000000998a59641000000095c1437410000000833903b81000000066af9e78100000004fe1ad301000000049aed3ca10000000335847f010000000335847f010000000242451c0100000002e7de58c100000002d990e58100000001b0b3b441000000016cc0e781000000012ffc5fa10000000079909b01000000016cdf148100000000799fb18100000000799fb181000000000000000,0xdb5000000000100000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,5],⟨[0],[1]⟩⟩,[(21498,.vote 1 2),(1592,.vote 3 4),(23068,.vote 4 5),(25704,.vote 5 6),(3093,.both 3 4),(4948,.nested 4 5),(6615,.nested 5 6),(13482,.late 1 7)],0x10000000c0df7fd710000000ae059be610000000a345e24310000000aa2c478710000000959879c1100000009f73f85d100000007a4c8e7d1000000080369c25100000006d4c3232100000005b156f54100000003cfe1708100000004b37d617100000002d8955fa100000002d8a7af210000000188eed201000000047f09307100000003fa43bd1100000002a425e3510000000239f6ad2100000001db01e84100000000be03cc81000000021f3a3dd100000000bdef142100000000bdfdba21000000000000000,0x2e400000de400800b20001000,6⟩,
  ⟨⟨[0,0,1,1,7,7,7],⟨[0],[1]⟩⟩,[(21265,.vote 1 2),(5605,.vote 3 4),(28554,.vote 4 5),(33812,.vote 5 6),(232,.both 3 4),(371,.nested 4 5),(496,.nested 5 6),(9664,.late 1 7)],0x10000000a930e1801000000099cd07801000000091d5c8481000000091d5c84810000000863dc1021000000097363c8c10000000757afb8c10000000757afb8c10000000650861b81000000045231e10100000004277136010000000253cf0081000000022911ff010000000229195201000000020c98e001000000005577ba01000000002abb7b8100000000239f9ac1000000000e3f7601000000002ab95801000000000e3c8f81000000000e403901000000000000000,0xdb280000090000c6dcc0802a400031ee601005001000000,10⟩,
  ⟨⟨[0,0,1,1,7,7,9,1],⟨[0],[]⟩⟩,[(15737,.height 7),(15621,.vote 4 5),(15784,.vote 5 6),(29293,.vote 6 7),(314,.successor 3),(4071,.nested 4 5),(8534,.both 5 6),(10647,.nested 6 7)],0x1000000108325a1010000000fd8df8a810000000e6bc55ac10000000e6bc55ac10000000c837569a10000000f5fc7bbe10000000d486cf5c10000000d486cf5c10000000b602284c100000007f69432e100000006d34c4e410000000734546d8100000005b00734f1000000048ce138a10000000369a454410000000807f448e100000006c6b164e100000006c6b164e100000005b034f70100000002d825ed3100000002d80a7aa10000000123408c010000000a41429f0100000008bb829ec100000008bb829ec10000000764d2f3a100000009af84ffe10000000829ca7fc10000000829ca7fc100000006d32054c100000003fb3248e100000003698aaa4100000003ca92c98100000002d7e5d6f100000001b4bfdaa10000000123233c410000000522f80ee1000000042ecf2ce1000000042ecf2ce10000000369b6a00100000001234431c100000001232e3c81000000000000000,0x40240020000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group47 : List Query := [
  ⟨⟨[0,0,1,1,7,7,9,2],⟨[0],[1]⟩⟩,[(15064,.vote 4 5),(13395,.vote 5 6),(23056,.vote 6 7),(878,.successor 3),(4583,.nested 4 5),(9519,.both 5 6),(14370,.both 6 7),(94,.late 1 6),(19042,.late 1 8)],0x1000000124b20c671000000113e49ac81000000103bd990e10000000fff69f5a10000000e15d2efb100000011034da5810000000ef40799210000000eb797fde10000000cce02212100000008f695539100000007aec6d761000000081c009b410000000666ef8841000000051f24f3f100000003d758ca21000000092c45a63100000007a0fd7e9100000007acc76c91000000066718d9a10000000333875801000000033376edb10000000147c51b410000000a338d96a100000009d50008a10000000852dbf5110000000931109e8100000007aeedb421000000047b63743100000003d77785a10000000444b14981000000033382c42100000001ebb82fd10000000147ce93a100000004b5bd99d100000003d781f9410000000147da5e610000000147cd3c81000000000000000,0x300000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,9,3],⟨[0],[1]⟩⟩,[(16257,.vote 4 5),(13410,.vote 5 6),(18300,.vote 6 7),(803,.successor 3),(5528,.nested 4 5),(7875,.both 5 6),(13981,.both 6 7),(3984,.late 1 6),(19863,.late 1 8)],0x10000001638b3401100000014aae468c100000013a38ed8f10000001368c20fd100000010fd03e1d100000014ad6e1a81000000121846a76100000011dd79de410000000f71b8a4410000000acf8845d1000000094436f04100000009c8003c6100000007b8de4d51000000062d715dd100000004a219f0410000000b3971dbe100000009453185a1000000095efc8a9100000007b8e9639100000003dc71108100000003dc747f61000000018b5ee5210000000beab45f510000000a09d8dac10000000b251ba05100000009443d0fc10000000567bc23e100000004a21a40e10000000525e38d0100000003dc7110810000000251042101000000018b5c260100000005bd591b5100000004a2289dc1000000018b61f4e1000000018b64b401000000000000000,0x101000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,9,5],⟨[0],[1]⟩⟩,[(17908,.vote 4 5),(15673,.vote 5 6),(16275,.vote 6 7),(11502,.both 1 2),(288,.successor 3),(5456,.nested 4 5),(658,.both 5 6),(7190,.both 6 7),(11570,.late 1 6),(13481,.late 1 8)],0x100000016b77b953100000010e26766a1000000110041f6210000001642cbcde100000010c49b36e10000001456d6a9610000000f7a2bec4100000014bcb5c4010000000f3e7f1c810000000aaba45be100000009257c208100000009a77b6b41000000079f3349a10000000618ebd8e10000000492b77c810000000b9c2cb2110000000717c2ca910000000c818d1021000000079f3b375100000003cf98b5c100000003cf92103100000001863681c10000000ea3bb452100000009e8a5ef010000000de0c07c210000000925a515810000000555e595c10000000492d89b410000000514d7e60100000003cfab0541000000024963948100000001864a7901000000088abbd4a10000000492c5aa81000000018643a94100000001863e5801000000000000000,0x448120000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,9,7],⟨[0],[1]⟩⟩,[(18314,.vote 4 5),(16776,.vote 5 6),(14100,.vote 6 7),(866,.successor 3),(5039,.nested 4 5),(9067,.both 5 6),(14500,.both 6 7),(1605,.late 1 6),(19733,.late 1 8)],0x1000000141da58e4100000012a419ba8100000011a2629a4100000011a2629a410000000f7cb928b100000012b541d3510000001039fd98210000001039fd98210000000e1452df6100000009db003bd1000000087297642100000008eaad1b81000000070a1e005100000005a1b22771000000043946c1610000000a42acd181000000087ba11e81000000087ba11e81000000070a2eedf100000003851776f100000003850b1d4100000001686ad8810000000926d85a710000000872a77d6100000004ed8a4611000000043956daa100000004b16c9201000000038512e311000000021ca70a3100000001687110610000000439544c41000000016874b9e100000001686ad881000000000000000,0x2120480000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,9,9],⟨[0],[1]⟩⟩,[(25690,.vote 2 3),(9217,.vote 4 5),(2837,.vote 6 7),(5290,.nested 2 3),(219,.nested 4 5),(9108,.both 5 6),(14398,.nested 6 7),(9285,.late 1 5),(23957,.late 1 8)],0x100000017ec37d8a1000000160029c4a1000000146de995e100000012f38acae10000000fe88c576100000019857b70c100000015d0bd192100000013d83eb521000000107fe7c4010000000a171529a10000000a17105d810000000a1719bba10000000a1717388100000005d12c912100000005d12c1ce10000001221e485810000000f111c35c10000000d57ad9e410000000aaec0e961000000055762bea100000005576875210000000222f86a010000001221e2eea10000000f111ad9010000000d57ac41810000000aaebfc6c10000000557619c0100000005576752810000000222f781810000000c498834c100000009dcb627010000000862575c010000000668d51d810000000222f02e810000000222f4c081000000000000000,0x240800000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated47 : group47.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group48 : List Query := [
  ⟨⟨[0,0,1,1,7,7,9,11],⟨[0],[1]⟩⟩,[(28466,.vote 2 3),(7540,.vote 4 5),(4930,.vote 6 7),(5065,.nested 2 3),(6155,.nested 4 5),(7862,.both 5 6),(13953,.both 6 7),(5409,.late 1 6),(20621,.late 1 8)],0x1000000137cb166d100000011feb0f8f100000010ca4f6cf10000000f600881710000000d44c6c09100000014b7994cc100000011d8b920a10000000ff3b8ae010000000db96dc3810000000890b4c8810000000890b32a210000000890b337410000000890b0d041000000052034b8c100000005203457410000000e88e153710000000bfd8b6f110000000a79c30a110000000899334101000000044c97c131000000044c95cba100000001b83a6ba10000000bfd9e43b1000000089942f231000000044ca77261000000044ca57cd100000001b846f96100000007d22384610000000528bb620100000001b83efbc100000001b83d6a81000000000000000,0x4c2400000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,9,13],⟨[0],[1]⟩⟩,[(16210,.vote 4 5),(13378,.vote 5 6),(8213,.vote 6 7),(6968,.both 1 2),(5483,.nested 4 5),(11491,.both 5 6),(16301,.both 6 7),(21956,.late 1 8)],0x1000000139f4ed4c10000000fbd22e1410000000f7078b841000000128de558410000000ead17f0f100000013d31940310000001028334971000000138ed0eca10000000f514aeec10000000945ff99910000000930c16a4100000008db352ad100000007a8b5b171000000056713fcb1000000049864a0410000000b98b845a100000007c0259a710000000b12fbe92100000007a8a9a2b100000003d44f150100000003d46459810000000188238d210000000caa30f1910000000930bcba41000000049856c2e100000003d45cd0a100000001881d8601000000074dc99c91000000049864284100000001881bb6e100000001882cba81000000000000000,0x12a8000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,9,15],⟨[0],[1]⟩⟩,[(20340,.vote 2 3),(11833,.vote 4 5),(7161,.vote 5 6),(7292,.vote 6 7),(5298,.nested 4 5),(11104,.both 5 6),(15753,.both 6 7),(21218,.late 1 8)],0x100000012afc206c100000011699bf4010000001050b4c0c10000001050b4c0c10000000e2ee6064100000012519701b10000001018be56610000001018be56610000000e3e34f33100000008f64e6341000000089a169451000000088f01d9110000000766cc00910000000538a807410000000470e51fe10000000abc66c73100000008e25bcc3100000008e25bcc310000000766afad0100000003b35b004100000003b3618501000000017af656a100000008e1b2bee10000000470dcf54100000003b3642801000000017af872a10000000470c96701000000017aec1001000000017af14701000000000000000,0x4850000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,9,23],⟨[0],[1]⟩⟩,[(17110,.vote 1 2),(23730,.vote 4 5),(20088,.vote 5 6),(16294,.vote 6 7),(394,.successor 3),(3619,.both 5 6),(7111,.both 6 7),(11653,.late 1 8)],0x10000000dc378b2410000000ba1231c610000000b1222f8410000000b1222f84100000009c11452b10000000cc38a7e910000000a122b2c510000000a122b2c5100000008c117baa100000007008629d100000006007ff98100000004683236d10000000377167ef100000004220fdf910000000322001701000000067567527100000004a26d6c7100000004a26d6c7100000003c08cb0e100000002802113d10000000194cbdeb10000000121cd5561000000030a377f01000000029b17f961000000014d8e8a2100000000de656c4100000000de4d20e1000000000000000,0x20424200000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,9,31],⟨[0],[1]⟩⟩,[(54077,.vote 2 3),(10814,.vote 4 5),(7467,.vote 6 7),(4766,.both 5 6),(8880,.both 6 7),(13996,.late 1 8)],0x10000000d8b65d9010000000cb442c4810000000bfaf815010000000a845c9de1000000097fd572710000000a2b5ad5410000000910a0e7410000000910a0e74100000007f021b181000000073fa91aa10000000615285c6100000004feb22661000000041351a9c10000000491ac306100000003b8f812c100000006d11b328100000005b661448100000005b661448100000004a5ad04e1000000030a8df47100000001c9c87b01000000014a16260100000002dbf0fd610000000124cbc6c10000000124c1d0c1000000000000000,0x20100000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,9,39],⟨[0],[1]⟩⟩,[(32064,.vote 4 5),(13880,.nested 4 5),(6940,.successor 5),(11876,.late 1 7),(29765,.late 1 8),(5475,.slope 6 7)],0x10000001fccd72d010000001f3d2deba10000001d15e5e7010000001d15e5e7010000001a06d609010000001b257b620100000017c91b090100000017c91b090100000015545575810000000e647437010000000be844720100000012453a9b010000000febf87c810000000a83a68001000000082a680b0100000011d6c3cc010000000f1fd286010000000f1fd286010000000d92b65e0100000005d129960100000009b1effa0100000003e0c664010000000ced5ad30100000009b202498100000005d13f8f0100000003e0d50a0100000003e0c66401000000000000000,0x4004000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,9,47],⟨[0],[1]⟩⟩,[(29055,.vote 4 5),(13979,.nested 4 5),(6989,.successor 5),(9433,.late 1 7),(32503,.late 1 8),(8041,.slope 6 7)],0x100000020067452410000001f75c71a410000001d4a9748410000001d4a9748410000001ab00dbcc10000001b56a7e24100000017f42ede0100000017f42ede01000000157af43d210000000f08e429810000000b21105a01000000143e1c7bc10000000f08fce1a10000000b211f0001000000073947870100000011f70f02410000000f3b31f8410000000f3b31f8410000000dab46358100000005dba9930100000009c3961aa100000003e7d0260100000009c3a86a2100000003e7decc0100000003e7db2281000000000000000,0x10020000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,9,55],⟨[0],[1]⟩⟩,[(65523,.vote 4 5),(6312,.late 1 7),(20880,.late 1 8),(7284,.slope 6 7)],0x100000013c0cd040100000013a3cefb01000000123bd0f001000000123bd0f0010000000faed0f80100000010b6d4dc010000000f31d8c8010000000f31d8c8010000000cea5eaa01000000099ae0a8010000000815e49401000000099ae0a8010000000815e494010000000690e88001000000050bec6c010000000aa2e48c01000000091de87801000000091de878010000000798ec6401000000048ef43c01000000048ef43c010000000309f82801000000048ef43c010000000309f82801000000000000000,0x30000008000000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated48 : group48.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group49 : List Query := [
  ⟨⟨[0,0,1,1,7,7,9,63],⟨[0],[1]⟩⟩,[(78171,.vote 4 5),(1881,.late 1 7),(19948,.late 1 8)],0x100000013efe4ae0100000012a05a4921000000117f5c4f01000000117f5c4f010000000f0ed3f001000000117f5c4f010000000f0ed3f0010000000f0ed3f0010000000c9e4b91010000000a2dc3320100000007bd3ad3010000000a2dc3320100000007bd3ad30100000007bd3ad301000000054cb274010000000f9b049c010000000d604d18010000000d604d18010000000b2595940100000006b0268c0100000006b0268c0100000004756f0801000000006ba1b601000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,9,73],⟨[0],[1]⟩⟩,[(5831,.vote 4 6),(835,.successor 3),(22708,.both 5 6),(24377,.late 1 5),(46250,.late 1 8)],0x100000032ec484b210000002e7edf77010000002aefbcf9210000002aefbcf9210000002322f20d610000003032af89a100000028362b436100000028362b43610000002069676361000000183d37fdc1000000156bdf1d01000000183d376f410000001583b3d1010000000d577d83410000000a9e07fc810000002cd24e4ae1000000278f3173e1000000278f3173e10000001fda4311c100000013bba3b0a100000013bba2fe810000000a56723c0100000017f5a260e100000012b28589e100000012b28589e10000000d9f2919210000000572dd84810000000572dcf601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,9,75],⟨[0],[1]⟩⟩,[(845,.successor 3),(4602,.gap 4 6),(23004,.both 5 6),(20093,.late 1 5),(51456,.late 1 8)],0x1000000341a0baf610000002f9de43f810000002c02d631610000002c02d63161000000241c0072210000003157a6fee100000029406bb02100000029406bb02100000021599020210000001911e2df41000000164f6cbc810000001911e5e3c1000000164f6fc1010000000e07c78fc10000000b4545cb81000000342f7b08a1000000291aa21fa10000002cb423218100000021cfa9f7410000001546baaee10000001546be74810000000b8056000100000012f0f04da10000000dcca2236100000005850c258100000005850f2a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,9,77],⟨[0],[1]⟩⟩,[(850,.successor 3),(4102,.gap 4 6),(23125,.both 5 6),(20722,.late 1 5),(51201,.late 1 8)],0x10000003450cff3a10000002fce9f8f810000002c2ec294a10000002c2ec294a1000000243d5617b1000000318a89d00100000029687ebaf100000029687ebaf100000021771487f1000000192471f331000000165e32ad61000000192467e111000000165e289b410000000e0b8641110000000b454b8f2100000034487791910000002cb412ec210000002933c3479100000021cfff8431000000153dc7ea21000000153dbb53810000000b71bea601000000130a5ab3910000000ddf269ea1000000058c7ae221000000058c70d001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,9,79],⟨[0],[1]⟩⟩,[(856,.successor 3),(3451,.gap 4 6),(23282,.both 5 6),(21542,.late 1 5),(50870,.late 1 8)],0x100000034987a0311000000300e6d7c910000002c684327110000002c68432711000000246901b1b100000031cd49d7d1000000299d18a531000000299d18a531000000219ddcd931000000193cc810e10000001671a8e1c1000000193cc4bda10000001671a58e810000000e108bf1a10000000b4578154100000037c8b924410000002cb42979410000002cb429794100000021d08f34e10000001532292c9100000015322504810000000b5ece04010000000df74b271100000005961fb94100000005961c6601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,9,95],⟨[0],[1]⟩⟩,[(1114,.successor 3),(30325,.both 5 6),(3398,.late 1 6),(65163,.late 1 8)],0x100000037d6c286d10000003379249d71000000300d5795d1000000300d5795d10000002883b180e1000000345d95c1f10000002c942450e10000002c942450e1000000250a77bbe10000002368831b310000001f23a91e01000000187151e6c100000014f80b21a100000013562381110000000f5191b1210000003c9c2de821000000318f073621000000318f07362100000026c1a560310000001c404ce32100000015d8fc33010000000e90a8220100000008092efa21000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,9,111],⟨[0],[1]⟩⟩,[(21309,.nested 4 5),(10654,.successor 5),(15374,.late 1 5),(52664,.late 1 8)],0x100000037ad0d20c10000003397379c81000000301277eec1000000301277eec10000002a411ce88100000032fb265c410000002b60912a410000002b60912a41000000258f36240100000017797e2d0100000012c7976881000000258f5719810000001f4ccb064100000012c7a9b8010000000e15bf4a010000002cb8aa2781000000251e14f581000000251e14f5810000001f4cb9ef410000000e15b0a401000000177998b9e10000000963d4dc010000000963d88581000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,9,127],⟨[0],[1]⟩⟩,[(8580,.vote 5 6),(19358,.gap 4 6),(72062,.late 1 8)],0x100000040e8f6df010000003c9546adc100000038db41050100000038db4105010000002f7a350d010000003b05173f0100000032f761650100000032f761650100000029b4c3f401000000214b4ae4010000001c3e76890100000026d353c6010000002036d7680100000019b954ba0100000013d5751a010000003a0e8721010000002fd6fb0d010000002fd6fb0d01000000259f6ef9010000001829218e010000001c7cce0201000000101b6bb401000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated49 : group49.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group50 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,1],⟨[0],[]⟩⟩,[(15357,.height 7),(16461,.vote 4 5),(15753,.vote 5 6),(29432,.vote 6 7),(306,.successor 3),(3973,.nested 4 5),(8328,.both 5 6),(10390,.nested 6 7)],0x1000000101cf88b410000000f76d4ce410000000e1288a5c10000000e1288a5c10000000c3606be810000000ed50a3f010000000cf66197410000000cd35b2a410000000b19dee58100000007c54af70100000006a92189010000000707cdf4c1000000058ceab9610000000470bafd0100000003548ffa01000000069ccaf381000000058d082ae100000002c68af34100000002c67b3d61000000011c36ca010000000a01cb3441000000088576b3c1000000088576b3c100000007371031810000000947f84d0100000007f76b0a4100000007d4649d4100000006a903bd8100000003e28b340100000003547d2b0100000003b32996c100000002c661c06100000001aa320401000000011c2266010000000414f2a54100000003549c8b81000000011c385f01000000011c2bcd81000000000000000,0x4802080000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,11,2],⟨[0],[1]⟩⟩,[(14724,.vote 4 5),(10312,.vote 5 6),(16435,.vote 6 7),(467,.successor 3),(6063,.nested 4 5),(12708,.both 5 6),(15856,.nested 6 7),(23435,.late 1 8)],0x10000001768a97c0100000017013d92e10000001566efd00100000014841d6801000000128fc5ea81000000156d2dad610000001379fd20a1000000129d0017c100000010de1a85810000000bdbb863c10000000a2a0cb7810000000aba94c2c100000008785aa84100000006c6b24f4100000005150614810000000a170a584100000008785b5a61000000043c2ff721000000043c2ab12100000001b1ac82010000000dc2aa2e210000000d0132ac410000000b02df07c10000000c285e16c10000000a2a0a2b0100000005eddc9cc1000000051507318100000005a58f3cc1000000043c2b6341000000028a830a4100000001b1ad1081000000063a805d01000000051502f98100000001b1ad108100000001b1a8d881000000000000000,0x200000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,11,3],⟨[0],[1]⟩⟩,[(12123,.vote 4 5),(6597,.vote 5 6),(12569,.vote 6 7),(548,.successor 3),(7118,.nested 4 5),(14919,.both 5 6),(18614,.nested 6 7),(27512,.late 1 8)],0x10000001a9d9bb0310000001919eca371000000184282fcf100000017383c7bf100000014ecdaf3a1000000174eab88110000001504a0cb91000000141a787ac1000000120dd1a3210000000d552b01d10000000b0cc007310000000c986c1d4100000009f1a25eb100000007f47a3b3100000005f7636c610000000bd879813100000009f1a338b100000004f8d6303100000004f8d5564100000001fd25cc010000000f442d4e410000000ced182af10000000e0e9e2ac10000000beea444e100000006f5cab79100000005f74ed02100000006a0fab94100000004f8c3e0b100000002fb9bbd3100000001fd17d461000000074fea019100000005f75cc7c100000001fd1f276100000001fd1e7901000000000000000,0x8000,5⟩,
  ⟨⟨[0,0,1,1,7,7,11,5],⟨[0],[1]⟩⟩,[(16470,.vote 4 5),(13014,.vote 5 6),(16737,.vote 6 7),(933,.successor 3),(5262,.nested 4 5),(9873,.both 5 6),(15517,.both 6 7),(1240,.late 1 6),(20954,.late 1 8)],0x1000000150c7a011100000013719fb01100000012667e29d100000012a7c0b2f1000000102bda2ab1000000130ead87b100000010ee2afb8100000010c4a51de10000000eb385c7010000000a4a7554f100000008d21e8681000000094f9d72610000000759d0560100000005e16e98310000000469155f0100000008d83087510000000759b7eb3100000003acdbf47100000003aceb3c2100000001785e17210000000b4dea3f51000000098e32c2a10000000a26fdb5d100000008d20d6a8100000005252c0401000000046904412100000004e6832d0100000003ace51c310000000234835e6100000001785930c1000000046901d841000000017851dfa100000001785e1901000000000000000,0x1080000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,11,7],⟨[0],[1]⟩⟩,[(17040,.vote 4 5),(14318,.vote 5 6),(16274,.vote 6 7),(952,.successor 3),(4934,.nested 4 5),(10342,.both 5 6),(15558,.both 6 7),(20582,.late 1 8)],0x100000013a0937de1000000122dbacda100000011387bc3e100000011387bc3e10000000f2a25362100000011b76cade10000000fd78063810000000f6a92e4010000000dc92c660100000009a67369a100000008457fba0100000008bb1ec1c100000006e48c6a010000000583a9da210000000422bb4b0100000008427f879100000006e4a0c1d10000000372507f61000000037244d5710000000160e86dc100000008f60f484100000008458aaf0100000004d345e9810000000422c670c1000000049865788100000003724757a1000000021164c7c10000000160ea6f810000000422cb60810000000160f191c10000000160e83d01000000000000000,0x42080000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated50 : group50.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [0,0,1,1,7,5,15,15,0,0,0,0,0] [0,0,1,1,7,7,11,7,0,0,0,0,0] 10 .many := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated4) (Vetted.all validated5)) (Vetted.join (Vetted.all validated6) (Vetted.join (Vetted.all validated7) (Vetted.all validated8)))) (Vetted.join (Vetted.join (Vetted.all validated9) (Vetted.join (Vetted.all validated10) (Vetted.all validated11))) (Vetted.join (Vetted.all validated12) (Vetted.join (Vetted.all validated13) (Vetted.all validated14))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated15) (Vetted.join (Vetted.all validated16) (Vetted.all validated17))) (Vetted.join (Vetted.all validated18) (Vetted.join (Vetted.all validated19) (Vetted.all validated20)))) (Vetted.join (Vetted.join (Vetted.all validated21) (Vetted.join (Vetted.all validated22) (Vetted.all validated23))) (Vetted.join (Vetted.all validated24) (Vetted.join (Vetted.all validated25) (Vetted.all validated26)))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated27) (Vetted.join (Vetted.all validated28) (Vetted.all validated29))) (Vetted.join (Vetted.all validated30) (Vetted.join (Vetted.all validated31) (Vetted.all validated32)))) (Vetted.join (Vetted.join (Vetted.all validated33) (Vetted.join (Vetted.all validated34) (Vetted.all validated35))) (Vetted.join (Vetted.all validated36) (Vetted.join (Vetted.all validated37) (Vetted.all validated38))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated39) (Vetted.join (Vetted.all validated40) (Vetted.all validated41))) (Vetted.join (Vetted.all validated42) (Vetted.join (Vetted.all validated43) (Vetted.all validated44)))) (Vetted.join (Vetted.join (Vetted.all validated45) (Vetted.join (Vetted.all validated46) (Vetted.all validated47))) (Vetted.join (Vetted.all validated48) (Vetted.join (Vetted.all validated49) (Vetted.all validated50)))))))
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
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H3_R1_H3_R1.H3 := by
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
