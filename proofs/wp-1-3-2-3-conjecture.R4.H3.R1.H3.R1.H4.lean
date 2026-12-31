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
def tree0 : Cover.Plan := .split [.split [.reserve,.reserve,.split [.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,7,7,11,7],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,11,9],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,11,11],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,11,13],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,11,15],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,11,23],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,11,31],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,11,39],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,11,47],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,11,55],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,11,63],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,11,75],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,11,79],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,11,95],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,11,111],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,11,127],true⟩ [⟨[],[0]⟩]],.leaf ⟨[0,0,1,1,7,7,13],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,15],true⟩ [⟨[],[0]⟩],.split [.leaf ⟨[0,0,1,1,7,7,23,0],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,23,0],false⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,1],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,23,2],true⟩ [⟨[],[0]⟩],.leaf ⟨[0,0,1,1,7,7,23,3],true⟩ [⟨[],[0]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve],.split [.reserve,.reserve,.reserve],.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck0 : Parts.check [0,0,1,1,7,7,11,7,0,0,0,0,0] [0,0,1,1,7,7,23,3,0,0,0,0,0] 12 .minima (Cover.root .minima) tree0 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group1 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,7],⟨[],[0]⟩⟩,[(6325,.height 5),(12877,.height 6),(9965,.height 7),(9965,.height 8),(23215,.vote 5 6),(16803,.vote 6 7),(17936,.vote 7 8),(2912,.nested 5 6)],0x1000000258a1e6e01000000212a8b1a01000000212a8b1a010000001ccaf7c6010000001ccaf7c6010000001880387a010000001ef0576c010000001a90c418010000001a90c41801000000164604cc010000000f9769c2010000000d5d3614010000000e1b474e010000000b2302660100000008e8ceb80100000006ae9b0a010000000e50a7db010000000b2302660100000005918133010000000591813301000000023a33ae010000000e7a4feb010000000d5d36140100000007cbb4e10100000006ae9b0a01000000076cac4401000000059181330100000003574d8501000000023a33ae0100000006ae9b0a01000000023a33ae01000000023a33ae01000000000000000,0x88,4⟩,
  ⟨⟨[0,0,1,1,7,7,11,9],⟨[],[0]⟩⟩,[(12920,.height 5),(12920,.height 6),(23257,.height 8),(12358,.vote 3 4),(13453,.vote 5 6),(4418,.vote 7 8),(10336,.nested 3 4),(10336,.nested 7 8)],0x100000027623eb001000000220a886901000000222f7f4d010000001cfcbfea010000001a19761a0100000015c4800f0100000025823154010000001f103a43810000001bffed9fc10000001666592a010000000dbc8e09810000000dbc7bba010000000dbc8e09810000000dbc7bba0100000007f5ebc38100000007f5e4708100000015a8bf91010000000e70835f8100000007384ad78100000007384ad78100000002e35876010000001adb61a80100000015a8a9980100000012c55fc8010000000e707110010000000738388801000000073838880100000002e349d0010000000e7071100100000008a9dd700100000002e349d00100000002e349d001000000000000000,0x200000,4⟩,
  ⟨⟨[0,0,1,1,7,7,11,11],⟨[],[0]⟩⟩,[(12136,.height 5),(12136,.height 6),(21845,.height 8),(15649,.vote 3 4),(12816,.vote 5 6),(5999,.vote 7 8),(9709,.nested 3 4),(9709,.nested 7 8)],0x1000000255545aea10000002050938a8100000020734c65610000001b91531c2100000018dae202a100000014c93ddaa1000000232f49ae910000001d7cfb5e210000001a3ba68b010000001559ad41c10000000d366232a10000000d3664f1c10000000d366232a10000000d3664f1c100000007c98752a100000007c98927610000001458390dc10000000d9023300100000006c811980100000006c811980100000002b66d700100000014583e8c010000000d9027c3e100000006c8162be100000006c8162be100000002b67119810000000d9026d981000000082348500100000002b66d700100000002b66d7001000000000000000,0x24080000,5⟩,
  ⟨⟨[0,0,1,1,7,7,11,13],⟨[],[0]⟩⟩,[(18385,.height 6),(10214,.height 7),(10214,.height 8),(24366,.vote 5 6),(18358,.vote 6 7),(10292,.vote 7 8),(8171,.nested 5 6)],0x100000025e5d60b41000000218f632441000000218f6324410000001d38f03d410000001d38f03d41000000191ceee2810000001f077e8bc10000001af07d19410000001a824a0a0100000016d47bbe810000000ffb25fc010000000db2b2d8010000000e757e65c10000000b6a3b20210000000921cc900100000006d9596c010000000e6202e8e10000000b6a3b202100000005b51fda0100000005b51b4621000000024873240100000010aa76f7410000000db2af2e8100000006d9596c0100000005b51b4621000000024873240100000006d955c281000000024873240100000002486f7a81000000000000000,0xa2,4⟩,
  ⟨⟨[0,0,1,1,7,7,11,15],⟨[],[0]⟩⟩,[(18255,.height 6),(10142,.height 7),(10142,.height 8),(24477,.vote 5 6),(18530,.vote 6 7),(10341,.vote 7 8),(8113,.nested 5 6)],0x100000025a162d9c10000002152c6c8c10000002152c6c8c10000001d042ab7c10000001d042ab7c100000018ef95ff810000001f0e7254c10000001abfd643c10000001abfd643c100000016ab418b810000000fde4f2c010000000d99fab8010000000e5b5bb9410000000b55988861000000091151d00100000006ccfd5c010000000e480306a10000000b5598886100000005aad3220100000005aac5666100000002445474010000000d99efbb8100000006ccfd5c0100000005aac56661000000024454740100000006ccf25f8100000002445474010000000244497781000000000000000,0xa2,4⟩,
  ⟨⟨[0,0,1,1,7,7,11,23],⟨[],[0]⟩⟩,[(6175,.height 6),(6175,.height 7),(6175,.height 8),(34750,.vote 5 6),(27202,.vote 6 7),(19522,.vote 7 8)],0x1000000140360790100000011f15f520100000011f15f52010000000fdf5e2b010000000fdf5e2b010000000dcd5d040100000010900938010000000e7e0811010000000e7e0811010000000c6c06ea0100000009a95ab6010000000848049c01000000063603750100000004d4ad5b0100000005855868010000000424024e0100000006e6ae82010000000585586801000000037357410100000002120127010000000161561a0100000004d4ad5b010000000424024e0100000002120127010000000161561a010000000161561a01000000000000000,0x20420000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,11,31],⟨[],[0]⟩⟩,[(12513,.height 7),(6716,.height 8),(32146,.vote 5 6),(27778,.vote 6 7),(14590,.vote 7 8),(6257,.both 6 7)],0x1000000151957584100000012f331f14100000012f331f14100000010cd0c8a4100000010cd0c8a410000000eb40f781100000011bb45aae10000000fa8dcc3210000000f8e8c19810000000d82b75c210000000a4d7400710000000901cb3ae100000006a6fdfcd10000000541048da100000005e6d888d10000000480df19a100000007674cf54100000006014c331100000003c0cb8d810000000240705c0100000001804ae8010000000480ea82e100000001804949a1000000018057efa1000000000000000,0x4000000000,4⟩,
  ⟨⟨[0,0,1,1,7,7,11,39],⟨[],[0]⟩⟩,[(24462,.height 7),(34246,.height 8),(11938,.vote 5 6),(19569,.nested 5 6),(9785,.successor 6)],0x1000000362115f0c10000002f916fb4c10000002f916fb4c10000002901c978c100000029fdc7b9c1000000255cb5104100000028add604410000002188e17e0100000022fe2537a10000001e126a5f6100000017b16f77010000001239b7d4010000001e125f62e1000000189a9ee6410000001239ab9f010000000dab3ee2810000001552d6c4c10000001322f8f68100000008338fcb010000000dab3126e10000000577ab6e010000001239b11d410000000dab4376610000000833971e010000000577ba14010000000577af1781000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,11,47],⟨[],[0]⟩⟩,[(24680,.height 7),(34552,.height 8),(11151,.vote 5 6),(19744,.nested 5 6),(9872,.successor 6)],0x1000000369cca08010000002ffe25e8010000002ffe25e801000000295f81c8010000002a5db4000100000025b20a2801000000290ac6600100000021d57fc001000000234e1600010000001e571ae8010000001845af200100000012635620010000002068ae320100000018d2e77801000000134eb408010000000dca8098010000001583956801000000134eb4080100000008464d28010000000dca80980100000005843370010000000dca80980100000005843370010000000584337001000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated1 : group1.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group2 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,55],⟨[],[0]⟩⟩,[(18151,.height 7),(25370,.height 8),(52870,.vote 5 6),(3610,.slope 7 8)],0x100000026e9149f01000000220bef4c01000000220bef4c010000001d2ec9f9010000001ea45eb10100000019f0badb010000001d2ec9f9010000001851a4a6010000001988f7228100000014abd1cf8100000013dec8cc010000000f8a56970100000013dec8cc010000000f8a5697010000000ede3817010000000b26a83c810000000e975a00010000000c28cb0001000000074bad0001000000074bad000100000004dd1e0001000000074bc2f90100000004dd2ca601000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,11,63],⟨[],[0]⟩⟩,[(18315,.height 7),(26111,.height 8),(51677,.vote 5 6),(3898,.slope 7 8)],0x100000027b84df00100000022c144320100000022c14432010000001dca3a74010000001f478a2d010000001a7adea0010000001dca3a740100000018d330b6010000001a10f325810000001519e9678100000014f985a8010000000fd2ec220100000014f985a8010000000fd2ec22010000001049d396010000000b52c9d8010000000ee51d3a010000000c69985b0100000007728e9d0100000007728e9d0100000004f709be0100000004f709be01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,11,75],⟨[],[0]⟩⟩,[(28395,.height 5),(11230,.height 6),(43798,.height 8),(588,.successor 4),(15990,.both 6 7)],0x100000043af58c0310000003a7306a3310000003a51615b31000000310f73b231000000310f73b23100000027cd80a71100000036f26c13c10000002de2ee43910000002d9fae77d100000024a1009a910000001b1beb97a1000000177388e2010000001b1be7b5e10000001773830f610000000e6a4c4be10000000b3ddc65c10000002b045207a100000021b98f5ea1000000142baa29b1000000142ba54f8100000009ca24440100000015f37d56510000000fddf4cf310000000658ca43c10000000658c66201000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,11,79],⟨[],[0]⟩⟩,[(28562,.height 5),(11979,.height 6),(43443,.height 8),(568,.successor 4),(15448,.both 6 7)],0x1000000440aac33410000003abd89e3410000003a9d099341000000314a7c8b41000000314a7c8b4100000027f7eb52c1000000373b08c8810000002e1935efc10000002dd83db0c100000024c6a8e7c10000001b33391681000000177f7fe4010000001b3332d181000000177f767c810000000e6e7ad3810000000b3d44fa010000002cb40f1f0100000021b7c58681000000141e3ac3c1000000141e32ed8100000009b5d412010000000ff5db844100000006625af101000000066254ac01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,11,95],⟨[],[0]⟩⟩,[(15107,.height 6),(62336,.height 8),(22557,.wait 6 7 6)],0x10000004519c1fa610000003c721881610000003c7218816100000033ca6f086100000033ca6f08610000002b5f4e7bc1000000386b91cee10000002fc3e855e10000002fc3e855e10000002758c7c94100000026161995c100000020ffcbca210000001996e9b101000000159062fe81000000144db4cb010000000fdb9eb20100000031d22058c100000026e1a365210000001c87e4fef100000014e65780010000000deee5000100000008e43898c1000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,11,111],⟨[],[0]⟩⟩,[(50000,.height 5),(50000,.height 8)],0x100000053d1ac100100000048a4a6300100000048a4a630010000003d77a050010000003d77a05001000000324a9a7001000000430e23400100000037e11d600100000037e11d60010000002cb41780010000001bf08eb001000000165a0bc0010000002cb41780010000002540be4001000000165a0bc00100000010c388d001000000306dc420010000002540be400100000010c388d0010000001bf08eb0010000000b2d05e0010000000b2d05e001000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,11,127],⟨[],[0]⟩⟩,[(90036,.height 8),(9964,.gap 5 7)],0x10000005a542a60810000005048c88b810000005038563f01000000462862e30100000045d147e5510000003b7224ba0100000046d57745610000003d11dfba810000003c5fb42801000000324fc0cc010000002e3a7ce80100000025771f26010000003191b47401000000283fcd700100000024e895e4010000001bf5b50c010000003635819a010000002b087bba010000001e2fda14010000002069ff1c01000000141fe6b801000000000000000,0x0,2⟩,
  ⟨⟨[0,0,1,1,7,7,13],⟨[],[0]⟩⟩,[(15718,.height 7),(48580,.vote 2 3),(17255,.vote 5 6),(5013,.vote 6 7),(4339,.nested 5 6),(9094,.both 6 7)],0x10000000fb95b1bc10000000df7a909c10000000c35f6f7c10000000a7444e5c10000000a7444e5c100000008e4bb58e10000000d436e09b100000009c009e5b100000009871c0f8100000008439febb100000004fd062aa10000000464a40b6100000004a1e84041000000038d87d351000000024baa72e100000001a14665c100000004750852e100000003a302660100000001365477c10000000136597681000000000000000,0x15010240000,5⟩,
  ⟨⟨[0,0,1,1,7,7,15],⟨[],[0]⟩⟩,[(11659,.height 7),(41568,.vote 2 3),(3000,.vote 4 5),(23760,.vote 5 6),(16033,.vote 6 7),(1286,.nested 5 6),(2694,.both 6 7)],0x10000000da803c6810000000c5a72b5810000000b5b66fba10000000a0dd5eaa10000000a0dd5eaa100000008f66484910000000b0ce1a4810000000871bf82810000000871bf82810000000738b5b3c1000000056403e3a10000000474850d4100000003ed17886100000002c4467dc10000000307231fe1000000020c4fc3c10000000113c66881000000005be585c1000000005bfb5d01000000000000000,0x4800900024000002000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,23,0],⟨[],[0]⟩⟩,[(44165,.height 8),(7826,.wait 4 5 4),(5585,.wait 6 7 6),(42423,.nested 7 8)],0x10000002b174f7c9100000025144f455100000024ea4e29d10000001ee04dc3510000001ee04dc35100000018bb4937310000001d5e49f2c1000000181f305481000000181f30548100000012ef13ac2100000013583215510000000e80e46e01000000144db982810000000f21847bc10000000f996919810000000b621bf68100000005126679910000000224e899c100000002b12aef810000000063ad940100000028f314ce910000002321eb615100000022f7ea45d10000001d1fc0a9510000001d1fc0a951000000172c92e7310000001b9dbcd8c100000016907a048100000016907a0481000000119234262100000011fb528f510000000d55dbb20100000012f0d9fc810000000e285289c10000000e6e605d810000000a9ac0ce810000000419348791000000015d8d71c100000001e9cfc781000000000000000,0x0,2⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated2 : group2.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group3 : List Query := [
  ⟨⟨[0,0,1,1,7,7,23,0],⟨[0],[]⟩⟩,[(23685,.height 7),(49475,.vote 3 4),(82,.wait 3 4 3),(3857,.both 5 6),(22901,.nested 6 7)],0x100000018581186d1000000185a31c7110000001510fb02110000001510fb021100000011e23981c100000011c4c2a5d10000000e7dac21110000000e7dac21110000000b3eb1f321000000080e7b626100000007f9f404610000000e78242d1100000008c18852110000000602a5c3a100000005f3403d21000000015609fa210000000146a473a10000000037200f01000000002cdc60010000001a941e0bd100000017615576d1000000176375b7110000001430ad22110000001430ad2211000000111859d1c100000010fae2f5d10000000dca3aa1110000000dca3aa1110000000aa1aea3210000000782c46ae100000007735ee4610000000ddb20dd11000000085161621100000005a3cb2c210000000599877d2100000000f72f62a100000000ecebb3a1000000000521d781000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,23,1],⟨[],[0]⟩⟩,[(34614,.height 8),(25962,.wait 4 5 4),(6567,.wait 6 7 6),(32857,.nested 7 8)],0x10000001b26bf42e100000018791dea610000001944332821000000169691cfa1000000169691cfa1000000142431b8b10000000e5b1e93610000000c789278a10000000c789278a10000000aa7a5f90100000016f679eb610000000c19fc44010000000f65899a4100000006bf4e8d41000000128e67dcc1000000087f6bf5810000000abc8a0c010000000264161c410000000721f9bd810000000064894e0100000016502abd61000000149fe349a1000000149fe349a100000012920c80b10000000c96b4b4610000000ae66d40a10000000ae66d40a10000000947c568010000001596995a610000000aec605a010000000e05a9094100000005c3f74a4100000011931099c100000007b6595981000000098eee2201000000019b0380410000000658e72181000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,23,2],⟨[],[0]⟩⟩,[(14719,.height 6),(36657,.height 8),(12975,.vote 7 8),(13711,.both 4 5),(21938,.nested 7 8)],0x10000002fac96827100000029d0a8a2710000002aedc237f10000002545c81af100000024a03496a10000002016f34b310000001ebaa5c7010000001b706998410000001a36963d4100000016baba42f10000001cef09f81100000013ffc3ca4100000016bab4f4810000000e946067e100000013ffbf5e310000000cb5957b010000000ece014691000000083991e10100000008398d74f1000000034a3a5a010000001c3c44c11100000017a36c3bc10000001383b930e10000000fec9d5d410000000cdc0b34f100000013105aea110000000bc631e9410000000cdc05e681000000065ace86e10000000bc62d7d31000000062120c70100000008398d74f1000000034a3a5a01000000034a36d061000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,23,3],⟨[],[0]⟩⟩,[(24488,.height 8),(47371,.vote 4 5),(105,.wait 4 5 4),(4799,.both 6 7),(23237,.nested 7 8)],0x100000018fb663641000000163f12e1210000001832c3d991000000161ca4bc310000001383d3dd3100000012d469de510000001116c130510000000f567516f10000000e0a0ca7710000000c00bde46100000008be39b9a100000008a3f04aa10000000e8bc8a1b100000008d832d671000000062280af21000000060ec99be100000001c9aa35a100000001b5f322610000000054b9e981000000004795320100000014b6bac2310000001198fd0d010000000e38204ef10000000b0633b56100000007e0e7c7e100000007cd30b4a10000000d913e72b100000008253dd971000000058cc3ef61000000057f9f37e10000000133ed75e10000000126c8be610000000006925bc1000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated3 : group3.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path0 : Parts.Route [0,0,1,1,7,7,11,7,0,0,0,0,0] [0,0,1,1,7,7,23,3,0,0,0,0,0] 12 .minima := by
  have v := (Vetted.join (Vetted.all validated1) (Vetted.join (Vetted.all validated2) (Vetted.all validated3)))
  exact ⟨tree0,pathCheck0,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree1 : Cover.Plan := .split [.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck1 : Parts.check [0,0,1,1,7,7,11,7,0,0,0,0,0] [0,0,1,1,7,7,23,3,0,0,0,0,0] 10 .one (Cover.root .one) tree1 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path1 : Parts.Route [0,0,1,1,7,7,11,7,0,0,0,0,0] [0,0,1,1,7,7,23,3,0,0,0,0,0] 10 .one := by
  have v := Vetted.nil
  exact ⟨tree1,pathCheck1,v⟩
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def tree2 : Cover.Plan := .split [.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.split [.leaf ⟨[0,0,1,1,7,7,11,7,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,23],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,55],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,63],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,127],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,135],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,143],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,151],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,159],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,167],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,175],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,183],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,191],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,207],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,223],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,239],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,7,255],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,7,7,11,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,13],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,15],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.split [.leaf ⟨[0,0,1,1,7,7,11,23,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,23,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,23,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,23,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,23,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,23,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,23,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,23,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,23,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,23,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,23,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,23,47],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,23,55],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,23,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,23,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,23,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,23,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,23,111],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,23,127],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,23,151],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,23,159],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,23,183],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,23,191],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,23,223],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,23,255],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,7,11,31,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,31,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,31,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,31,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,31,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,31,11],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,31,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,31,15],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,31,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,31,31],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,31,39],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,31,47],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,31,55],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,31,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,31,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,31,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,31,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,31,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,31,127],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,31,159],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,31,191],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,31,223],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,31,255],false⟩ [⟨[0,1],[]⟩]],.leaf ⟨[0,0,1,1,7,7,11,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,47],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,55],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,75],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,11,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,7,13,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,13,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,13,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,13,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,13,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,13,11],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,7,13,13],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,13,15],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,7,13,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,13,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,13,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,13,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,13,55],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,7,13,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[]⟩],.leaf ⟨[0,0,1,1,7,7,13,77],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,13,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,13,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,13,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,13,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,7,15,2],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,15,3],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,15,5],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,15,7],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,15,9],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,15,11],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,15,13],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,15,15],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,15,23],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,15,31],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,15,39],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,15,47],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,15,55],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,15,63],false⟩ [⟨[0,1],[2]⟩,⟨[0,1,2],[3]⟩,⟨[0,1,2,3],[]⟩],.leaf ⟨[0,0,1,1,7,7,15,79],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,15,95],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,15,111],false⟩ [⟨[0,1],[]⟩],.leaf ⟨[0,0,1,1,7,7,15,127],false⟩ [⟨[0,1],[]⟩]],.split [.leaf ⟨[0,0,1,1,7,7,23,2],false⟩ [⟨[0,1],[]⟩],.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.split [.reserve,.reserve,.reserve,.reserve,.leaf ⟨[0,0,1,1,7,7,11,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,11,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,11,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,11,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,11,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,11,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,11,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,11,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,11,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,11,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,11,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,11,75],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,11,79],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,11,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,11,111],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,11,127],true⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,1,7,7,13,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,7,13,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,13,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,13,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,13,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,13,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,13,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,13,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,13,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,13,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,13,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,13,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,13,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,13,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,13,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,13,77],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,13,79],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,13,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,13,111],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,13,127],true⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,1,7,7,15,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,7,15,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,15,3],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,15,5],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,15,7],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,15,9],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,15,11],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,15,13],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,15,15],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,15,23],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,15,31],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,15,39],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,15,47],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,15,55],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,15,63],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,15,79],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,15,95],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,15,111],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,15,127],true⟩ [⟨[0],[1]⟩]],.split [.leaf ⟨[0,0,1,1,7,7,23,1],true⟩ [⟨[0],[]⟩],.leaf ⟨[0,0,1,1,7,7,23,2],true⟩ [⟨[0],[1]⟩],.leaf ⟨[0,0,1,1,7,7,23,3],true⟩ [⟨[0],[1]⟩],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve],.reserve,.reserve,.reserve,.reserve]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem pathCheck2 : Parts.check [0,0,1,1,7,7,11,7,0,0,0,0,0] [0,0,1,1,7,7,23,3,0,0,0,0,0] 10 .many (Cover.root .many) tree2 = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group4 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,7,2],⟨[0,1],[]⟩⟩,[(14846,.height 8),(14190,.vote 4 5),(12020,.vote 5 6),(14681,.vote 6 7),(12611,.vote 7 8),(624,.successor 3),(3237,.nested 4 5),(6784,.both 5 6),(10205,.both 6 7),(10801,.nested 7 8)],0x1000000129caa2d1100000010b883ea51000000101e0178d10000000eeb89d7e1000000104ad5ee610000000f5d6942610000000e7b736fc10000000d906a1f610000000a661271c1000000090ae8982100000009581463e100000007afb5b35100000006c8224921000000056cee4e6100000008952f3191000000073bef962100000004856c32c1000000048577a92100000002b67216a100000008234f2bf100000007afb3185100000004f9139a9100000004856d65d100000004f91f10f10000000411b8d7f100000003038c84c10000000242b0fc6100000004857663610000000242afc0010000000242bb366100000000e774ee010000000cbc3222110000000b4bc6565100000009f286bae10000000a64662561000000090b21796100000006548442c1000000056d14e02100000005ba40abe100000004859c7251000000039e09082100000002b68f8461000000056b13a79100000004858e83210000000242c7dfc10000000242d3562100000000e7883aa100000005e0a1b311000000056d008ee1000000032a27759100000002b67c30410000000303a7fc010000000242c7dfc1000000015b34759100000000e77f0f2100000002b683618100000000e77e120100000000e7873d81000000000000000,0x803a8081020000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,11,7,3],⟨[0,1],[]⟩⟩,[(14380,.height 8),(14613,.vote 4 5),(12654,.vote 5 6),(15713,.vote 6 7),(11985,.vote 7 8),(605,.successor 3),(3135,.nested 4 5),(6570,.both 5 6),(9884,.both 6 7),(10461,.nested 7 8)],0x10000001171a6e14100000010325e6e010000000f9cb91a810000000e73d863610000000fc7de79d10000000ee1e5e1c10000000e070d30810000000d236476410000000a12b425a100000008c24976c1000000090d2039410000000771ff2fd10000000691cb786100000005416a07c100000008502a18b10000000701c3ab11000000046122d891000000046132806100000002a0b9a30100000007e2075fa10000000771cc07e100000004d142e431000000046110cab100000004d1528c0100000003f109296100000002eb774281000000023092833100000004610f16c1000000023089d5510000000230997d2100000000e03f3a010000000af0e3120100000009a27ca4610000000a108a22c100000008c2285441000000062197a0a100000005414c8ec1000000058c235141000000046121e4d10000000380ee2d6100000002a0ac59c1000000053f50d9a100000004610a0901000000023084c7910000000230946f6100000000e03b2f0100000005b17250e100000005413b98410000000310c87c2100000002a09b01c100000002eb71c44100000002308def5100000001505a37e100000000e035fbc100000002a099a50100000000e02f0a4100000000e03b9081000000000000000,0x100328240800c0080000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated4 : group4.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group5 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,7,5],⟨[0,1],[]⟩⟩,[(13536,.height 8),(14576,.vote 4 5),(14183,.vote 5 6),(16848,.vote 6 7),(11998,.vote 7 8),(569,.successor 3),(2951,.nested 4 5),(6185,.both 5 6),(9305,.both 6 7),(9848,.nested 7 8)],0x10000001024f594510000000eb1f86f510000000f3ed8e3510000000d9a8abb310000000edacf06510000000d7575ddc10000000dc130da810000000c5e046401000000097b35b771000000083ea7d5010000000884fadf2100000007020a4ac1000000062ef3203100000004f25db281000000074654c3310000000698721a11000000041f40ed91000000041f43b861000000027923c0a1000000076ba4ead100000007023081910000000488e39061000000041f679be10000000488e65b4100000003b5d33ca100000002bf8e0281000000020fae5591000000041f48cd31000000020f9d88c1000000020fa053a100000000d30770010000000a4cac43510000000911e1d331000000093887f281000000083edf340100000005c5943f7100000004f28a15010000000538dd1f21000000041f7042c1000000034c5918310000000279476281000000041f5999f1000000020fae5591000000020fb1206100000000d314e0a1000000055c03e06100000004f28bb18100000002e2cb2d4100000002794b732100000002bf9e7d41000000020fbc1131000000013ca4e6a100000000d31da141000000027932cdc100000000d31030a100000000d3126c81000000000000000,0x18a06861020600000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated5 : group5.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group6 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,7,7],⟨[0,1],[]⟩⟩,[(12809,.height 8),(14801,.vote 4 5),(14319,.vote 5 6),(19931,.vote 6 7),(10832,.vote 7 8),(539,.successor 3),(2793,.nested 4 5),(5853,.both 5 6),(8805,.both 6 7),(9319,.nested 7 8)],0x10000000f4708a7910000000de7fc7d910000000de7fc7d910000000cdf8d65310000000ded15c8910000000cbc45e2010000000c7ea032c10000000bb3db740100000008f8dce5f100000007cd344981000000080fe7e7a100000006a1b1088100000005d9f1c23100000004ae527a8100000006e2562f91000000063dc7f03100000003e6939d3100000003e6a6ec2100000002572694a100000007059f65d100000006a1a28e91000000044a839e0100000003e6901b81000000044a96ed010000000382c927210000000299beca8100000001f346439100000003e69d483100000001f343326100000001f356816100000000c7b30c01000000089534a33100000007cd5c38010000000576372ff100000004ae68198100000004f11bb7a100000003e6be5e81000000031eff1831000000025739568100000003e6ae14f100000001f353ff3100000001f3674e2100000000c7c07ca1000000051252726100000004ae5a458100000002bb157bc1000000025726a3a10000000299da41c100000001f35d26f1000000012b9de0a100000000c7b85d410000000257312dc100000000c7b5e92100000000c7c55b81000000000000000,0x39a0cc060380000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated6 : group6.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group7 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,7,9],⟨[0,1],[]⟩⟩,[(10294,.height 8),(14675,.vote 4 5),(15797,.vote 5 6),(24901,.vote 6 7),(13279,.vote 7 8),(2148,.nested 4 5),(4503,.both 5 6),(6388,.both 6 7),(8015,.both 7 8)],0x10000000b485eec710000000a21db6a710000000a21db6a71000000093276ae910000000b61711a010000000a4c6d4ec10000000a1e9f66e1000000093546e7c10000000677321e51000000062a7f01410000000600e20df1000000053eb536510000000455909c1100000003b95a28c100000005b46c257100000004ea1ad961000000031a7dd1c1000000031a6c0c8100000001e1e695a1000000058627737100000005273f41f100000003648f0811000000030d6ba3e10000000342d4ead100000002c31fba6100000001dc99aab1000000018d3949d1000000030d6b8561000000018d421d31000000018d3057f100000000a41d38610000000788c1c7c100000006c5cc98b10000000697feb0d10000000600b4cde1000000039a0a1fc100000003004ef10100000001cd027fa10000000378a0dce100000003005e2d01000000018034c4d1000000018022ff910000000099ac24e1000000039a043a6100000001cd05b12100000001802094d10000000099aa35e100000001cd0598c10000000099b145610000000099a30e01000000000000000,0xe68001d4f4d0007003ce3c5210400000000000000000000000000000000000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated7 : group7.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group8 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,7,11],⟨[0,1],[]⟩⟩,[(10014,.height 8),(14539,.vote 4 5),(16035,.vote 5 6),(25389,.vote 6 7),(13885,.vote 7 8),(2055,.nested 4 5),(4307,.both 5 6),(6110,.both 6 7),(7666,.both 7 8)],0x10000000b0922a38100000009eaa1e98100000009eaa1e9810000000900daa0310000000af40116f10000000a0e8a4c2100000009c27d0d4100000008febc6361000000065a664ad1000000060c3acf2100000005e48260610000000525f7eb810000000446ee21f100000003acb56761000000059413a6e100000004cdc317f1000000030feba3b1000000030fef094100000001e0297481000000056cae42e100000004f9d69311000000035932f78100000002f768d5b1000000033269677100000002b2d6a01100000001d8b3d8a10000000187f7a31100000002f7691e610000000187f614a10000000187f97a3100000000a6983541000000067a45274100000005bdc359210000000371d9fa2100000002dee3312100000001b8ecc7a10000000351e69ca100000002dee22851000000016f6f1e91000000016f7284210000000092f90a010000000371df312100000001b8eedc21000000016f7498210000000092fab3a100000001b8ef16410000000092f974e10000000092fc2c81000000000000000,0x734000f53d34001c00f38f4a42080000000000000000000000000000000000000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated8 : group8.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group9 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,7,13],⟨[0,1],[]⟩⟩,[(9943,.height 8),(14801,.vote 4 5),(16141,.vote 5 6),(25460,.vote 6 7),(14141,.vote 7 8),(1991,.nested 4 5),(4174,.both 5 6),(5921,.both 6 7),(7429,.both 7 8)],0x10000000b0a8c9be100000009ee13e6e100000009ee13e6e10000000904b285610000000aef401e2100000009eacf726100000009df99122100000008fbd2e0c100000006659274610000000612ff6b4100000005ec6bc5f1000000052cf586e10000000454daafe100000003b8944241000000057520b52100000004cd59fdb10000000319de2b710000000319cb252100000001eca09e010000000574ed99e100000004e384fc7100000003643ccaa100000002f101828100000003352dbff100000002b1e3068100000001e1f447e1000000018ce57b2100000002f10c0521000000018cf43f91000000018ce1394100000000af18ae21000000061c9154710000000590577a2100000003569cb2c100000002c81f257100000001ab4a37e100000002c8383db1000000016420782100000001640d71d1000000008e6f41c100000003569a732100000001ab4eed810000000164090111000000008e6bb46100000001ab575601000000008e7784c1000000008e684c81000000000000000,0x734000ea7a50007003ce70841000000000000000000000000000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated9 : group9.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group10 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,7,15],⟨[0,1],[]⟩⟩,[(9829,.height 8),(14867,.vote 4 5),(16218,.vote 5 6),(25618,.vote 6 7),(14444,.vote 7 8),(1941,.nested 4 5),(4069,.both 5 6),(5772,.both 6 7),(7242,.both 7 8)],0x10000000af6134f6100000009dcdd906100000009dcdd906100000008f57630110000000acff401a100000009d5c8d1e100000009ac65684100000008e8ea52e1000000065f6df4b1000000060b0981a100000005e57239a10000000526e79ea100000004543a7ed100000003b7fd75e1000000056b4dc4c100000004c3da1f9100000003195fc7f1000000031950bd3100000001efd23841000000056f018f2100000004cdc3c8b10000000363d22f8100000002e7cb1c8100000003309a9ae100000002ac3abb1100000001e3779561000000018ca6fa5100000002e7d7d401000000018cb4db71000000018ca5d0b100000000b27cae41000000056c7aeba1000000034116c8a100000002b6333cc100000001a0876b2100000002b64b0ce1000000015b281451000000015b190991000000008ad8dbc10000000341177ca100000001a08c3561000000015b151761000000008ad5b3a100000001a09661c1000000008ae0ce21000000008ad4c581000000000000000,0xe68001d4f4a000e0079ce104010000000000000000000000000000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated10 : group10.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group11 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,7,23],⟨[0,1],[]⟩⟩,[(7759,.height 8),(20866,.vote 4 5),(19624,.vote 5 6),(26450,.vote 6 7),(13919,.vote 7 8),(394,.both 3 4),(2008,.both 5 6),(3742,.both 6 7),(5238,.both 7 8)],0x100000009dd7d7b21000000090054f841000000090054f841000000083973870100000008f250a9b10000000831bce38100000008198e17c1000000076adde481000000064bf38d01000000057d62cf0100000003f076fc210000000337608c61000000043388bf810000000364fce60100000003fe1cd9810000000374f1726100000002d418b9c100000001c53d75e100000001c7eefc0100000003f08b6b6100000003b2c6b3c100000002dc4a1b71000000029e8a4851000000023a74374100000001b7e29ec100000001dad40221000000016a1b4de10000000202dd8ca1000000016a0850f100000000ce818f2100000000a64841c1000000035fae652100000002e441c80100000001ed8bd96100000001722420c10000000134641561000000007b5e788100000001afe3bf610000000172265e8100000000b91fac21000000007b672fc1000000007b57ff01000000000000000,0x24000394080e474480001cc2403cf0f4488030040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,7,7,11,7,31],⟨[0,1],[]⟩⟩,[(8029,.height 8),(20088,.vote 4 5),(19394,.vote 5 6),(28144,.vote 6 7),(13273,.vote 7 8),(2024,.both 5 6),(3770,.both 6 7),(5277,.both 7 8)],0x100000009df7cc07100000008f9c6997100000008f9c69971000000082b584ca10000000978c6bac100000008a5573431000000088cf908f100000007cab9d1c100000006315c4a4100000005b85fa4210000000459b975a100000003a714569100000004376047e1000000038fd3ed6100000004600f75f100000003c3953f2100000002f7eb42c100000002110dc1f100000001e39bcfa1000000048da8368100000003e114b4710000000342607ee100000002b2ace4c1000000026174235100000001e9e773a100000001e554f441000000017bec7871000000022e1e8311000000017bfd0aa100000000f74d849100000000b3aa092100000002e9b77fa10000000174d5d2010000000136c22bf1000000007c47bd610000000174e04781000000007c465741000000007c539901000000000000000,0x80e50007870200000e403c70f4a20401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated11 : group11.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group12 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,7,39],⟨[0,1],[]⟩⟩,[(3243,.height 6),(8023,.height 8),(23841,.vote 4 5),(22371,.vote 5 6),(25947,.vote 6 7),(10123,.vote 7 8),(2595,.nested 4 5),(836,.successor 5),(3021,.both 7 8)],0x10000000dab8397610000000c6930f1610000000c6930f1610000000b57b339310000000c84c8ac910000000b427606910000000b427606910000000a30f84e610000000871641191000000074aa926c10000000883aa92a1000000070eb0ac610000000655120ec1000000051df5dda100000004d2233641000000041d6def1100000002aa3e46b10000000443afb05100000002afbd7b6100000005908c28110000000533c3b7110000000363ce85910000000307061491000000044e90f60100000003a564197100000002cb0030210000000221d0946100000002aa48a01100000001371bdf910000000221de500100000000fb15fb21000000049752a621000000039fe3bd7100000002e6451fd1000000022cb3ec4100000001cff8bc8100000000b9918521000000026a9e16c100000001cff7f0a1000000011659530100000000b990e20100000000b99bde81000000000000000,0x129380008200699090766418301a600006000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,11,7,47],⟨[0,1],[]⟩⟩,[(5783,.height 7),(4967,.height 8),(22931,.vote 4 5),(22002,.vote 5 6),(27697,.vote 6 7),(10623,.vote 7 8),(2483,.nested 4 5),(620,.successor 5),(2892,.both 6 7)],0x10000000d18b1ae210000000be52254210000000be52254210000000adb275a210000000c14d10c210000000aea60f8c10000000ade37454100000009da5125010000000820dfe6210000000713dffd810000000839997b4100000006de9a13410000000620da428100000004ff07ec8100000004ab9ede0100000003f461880100000002912e36810000000429d32c0100000002a30fd98100000005a6fd722100000004fef267c1000000039e4c53a100000002ea1795c100000004988694410000000389f83e0100000002de0158210000000214fa2ce1000000029130f781000000012dfb21010000000214eb4ea100000000f8bcc2010000000378056c410000000214d1a68100000001bbfb470100000000b196558100000001bc0d968100000000b1a4fb8100000000b1991681000000000000000,0x2527000108034c84874c861a034c000180000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,11,7,55],⟨[0,1],[]⟩⟩,[(7954,.height 8),(26667,.vote 4 5),(20961,.vote 5 6),(26999,.vote 6 7),(9465,.vote 7 8),(102,.successor 3),(2776,.both 6 7),(5076,.both 7 8)],0x10000000aa02047c100000009bf7a83c100000009bd88614100000008ef026f0100000009a5e1510100000008cdfd284100000008c250594100000007f803f48100000007065a70a1000000060a05ae01000000052ffe4c810000000438ffb041000000051db29401000000041c076781000000034a22afe100000002c680d9a1000000024b0169c1000000024b0169c10000000218b0008100000004391925c100000003e6c3a0c100000002efbcbdc1000000029d66b1c100000002db68424100000002332b8d810000000244f562c100000001b663936100000001a66012410000000101b1de410000000101b1de4100000000ba075481000000029298ec4100000001edf16a0100000000a4a1578100000000f705918100000000a4aebb01000000000000000,0x4a4e001000801a64241da73060d0340100000000000000200000000000000000000000000000000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated12 : group12.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group13 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,7,63],⟨[0,1],[]⟩⟩,[(7853,.height 8),(26724,.vote 4 5),(22537,.vote 5 6),(25691,.vote 6 7),(9539,.vote 7 8),(2674,.both 6 7),(4982,.both 7 8)],0x10000000a6d82ab01000000098cd59401000000098cd5940100000008bc41f18100000009a083cf3100000008c845f62100000008bd06f8e100000007f212d50100000006dab4da81000000060546c0c1000000052163c10100000004363cb42100000004f927c38100000004187aac810000000348b801a100000002c4a555210000000249709fe10000000249709fe10000000216baac81000000046f06df1100000003e4104f410000000331bd4911000000029b87bc0100000002d3f2b2c10000000231875d61000000024366f54100000001b4db9ec100000001a52d1ee10000000100e574e10000000100e574e100000000b93b95c100000001ecc7eb4100000000a443810100000000a440e941000000000000000,0x600008401a642434cc30c30040000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,11,7,75],⟨[0,1],[]⟩⟩,[(3954,.height 7),(8605,.height 8),(17778,.vote 4 5),(24030,.vote 5 6),(24552,.vote 6 7),(5843,.vote 7 8),(1978,.successor 3),(3163,.nested 4 5),(6629,.both 5 6),(3469,.successor 6)],0x10000000eae7ceb810000000d7fc35c810000000d7fc35c810000000c046b68d10000000d227eb6c10000000c9d8d9ce10000000bbb2d00c10000000b2233f721000000087b7aa43100000007993fce610000000815a6c08100000007007c9d4100000005d4c6221100000004f287e821000000096903c3a100000007cbda95f1000000051447aba10000000514512a21000000032e04ac0100000006517832d100000005e060b72100000003aac75a310000000339ac7a6100000003aacef291000000031f3fd69100000001e652c411000000017534802100000004bfa9f471000000028a1ccca1000000028a264b210000000125e26001000000057556e121000000046b1ee371000000023591bba100000002359b3a2100000000e23fec0100000002a6a596c100000000e234aa2100000000e23c4281000000000000000,0x994d238001329a47008000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,11,7,79],⟨[0,1],[]⟩⟩,[(3887,.height 7),(8379,.height 8),(17250,.vote 4 5),(22718,.vote 5 6),(25979,.vote 6 7),(6558,.vote 7 8),(2026,.successor 3),(3110,.nested 4 5),(6518,.both 5 6),(3574,.successor 6)],0x10000000e4e725e010000000d297a5e010000000d297a5e010000000bb4880c610000000cc246a7710000000c4b3f0b410000000b6353db810000000ad644ddc1000000083ad5bfa1000000075c82d94100000007d46e420100000006c2d11af1000000059f953fe100000004c132a1c1000000091309d7310000000783d3e39100000004db67e23100000004db6fb3c100000003044df601000000062f3e4a6100000005c03058c10000000393f677a10000000324d8ce410000000393fcb8e100000003088516e100000001d72071e10000000167f310c10000000499c94b21000000026db49c31000000026dbc6dc10000000112f1be010000000458203621000000022c0b8731000000022c1358c100000000de6a7a01000000029b48e48100000000de6b8bc100000000de71cd01000000000000000,0x4d4d2380026aa301000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated13 : group13.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group14 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,7,95],⟨[0,1],[]⟩⟩,[(4159,.height 7),(6647,.height 8),(24050,.vote 4 5),(23436,.vote 5 6),(27291,.vote 6 7),(6667,.vote 7 8),(1386,.successor 3),(3874,.both 5 6),(2488,.successor 6)],0x10000000d89ed82810000000c7c6b5e810000000c7c6b5e810000000b27bffc210000000c2514e9d10000000b8e90fe410000000aefe8b3010000000a39e03241000000085dd340e1000000076fe8a3c1000000060ae3f2a1000000051cee82410000000593e685a100000004a5f11541000000079afe1e51000000064652bbf100000004a5e17a910000000340edfb0100000002c9f08e010000000593dee021000000051cfc834100000003b7ecfee10000000340ffcec10000000252fa588100000001dc033c1100000001dbfb1da10000000165031a4100000003b7e1d9210000000252ee59910000000164f8470100000000edfada010000000252ee599100000000edfada0100000000edf70741000000000000000,0x2840029a4600000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,7,111],⟨[0,1],[]⟩⟩,[(4394,.height 7),(7909,.height 8),(25340,.vote 4 5),(35814,.vote 5 6),(19831,.vote 6 7),(3198,.vote 7 8),(3515,.nested 4 5)],0x10000000eeb8f01c10000000d8b9124c10000000d8b9124c10000000c44b770010000000dbdd975410000000c5ddb98410000000c5ddb98410000000b1701e38100000009527365810000000824bdd9010000000a6d460ba100000008bb9284c1000000078de13e01000000062de3610100000007123e8be100000005cb64d72100000003d48ef30100000006225639c100000003f938ef81000000064918b601000000059919c781000000045241e78100000003a242f90100000005eacb2ba100000004b6ce42c100000003891cfc0100000002a6d5bd0100000003d48b498100000001ddb47b01000000036ff614a100000001c48e7e0100000002748c822100000000fb6d3c0100000000fb699281000000000000000,0x2080001000600000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,7,127],⟨[0,1],[]⟩⟩,[(4984,.height 7),(4984,.height 8),(19486,.vote 4 5),(26784,.vote 5 6),(34102,.vote 6 7),(9660,.vote 7 8)],0x10000000d5e3dc0010000000c410df0010000000c410df0010000000b23de20010000000c410df0010000000b23de20010000000b23de20010000000a06ae500100000008e97e800100000007cc4eb001000000073db6c801000000062086f80100000006af1ee0010000000591ef100100000005d93b040100000004bc0b340100000003e627580100000003e627580100000003578f70010000000474bf400100000003e627580100000003578f700100000002c8f7880100000002c8f78801000000023a5fa001000000023a5fa00100000001abc7b80100000002c8f7880100000001abc7b80100000001abc7b801000000011d2fd001000000011d2fd001000000000000000,0x102000000100000000000000000000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,11,7,135],⟨[0,1],[]⟩⟩,[(4747,.height 4),(35482,.height 8),(572,.successor 3),(11383,.gap 4 7),(12905,.nested 5 7),(15559,.both 6 7),(19352,.successor 7)],0x1000000260c2ceb11000000219d946011000000243c678ef100000022da5a01c1000000215c1e90110000001d0e3de5c10000001e7f2d3f510000001cd7fc807100000018a33b40a100000013d4873d0100000018a31fc96100000013d47059a10000000f9fab19510000000c04a4910100000013ef9d0e6100000013d47c7fd10000000c04b325310000000c0497adf100000005687b89610000001cd80614f1000000193cf2280100000013d48ff011000000103981305100000013d4790cb1000000103965b9110000000c04a47941000000090374fb310000001039744d41000000090381216100000009036a3e01000000039af74c0100000013d48ff01100000010398130510000000c04bff08100000009038bde910000000c04a47941000000090374fb31000000056885e3b1000000039affe3610000000903812161000000039b099b81000000039af74c01000000000000000,0x0,3⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated14 : group14.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group15 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,7,143],⟨[0,1],[]⟩⟩,[(5257,.height 4),(35749,.height 8),(11203,.gap 4 7),(13168,.nested 5 7),(15333,.both 6 7),(19289,.successor 7)],0x100000026e988e951000000225457ff5100000024b75e15b1000000233abfb6e1000000225457ff510000001ddf654c610000001f3d9ce1710000001d6ef4949100000018d8e5cc21000000143c4e527100000018d8e5cc21000000143c4e52710000000fe2d392b10000000c438f12010000001474870a41000000143c4ec5510000000c438f9bd10000000c438f9bd10000000584d436210000001fe090d22100000019c0f057310000001554cfcd91000000108e513a310000001554cfcd91000000108e513a310000000c9ffb6d1100000009329ec121000000108e51c40100000009329f340100000009329f340100000003add94801000000108e513a3100000009329ec12100000009329ec12100000003add8ec2100000009329f340100000003add9480100000003add94801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,11,7,151],⟨[0,1],[]⟩⟩,[(36211,.height 8),(8493,.vote 6 7),(653,.successor 3),(653,.gap 4 7),(18432,.gap 5 7),(17779,.both 6 7),(17779,.successor 7)],0x100000021119f01710000001d184c6f71000000200991b0510000001eaffb0c910000001ccd91937100000018f9a1f9e10000001ad0f09a11000000191f0d41f10000001c2730a1e100000016a8f18e41000000150054f25100000010cef63b51000000128a393ea10000000e6b893ea100000010bc36e50100000010ceeb26710000000dbbacedb1000000086c22a391000000062e1314e10000001c52a5357100000017063f6d1100000016a8cd8a71000000128a289f51000000120c2b24110000000de7484a510000000dbba763410000000a4cc5da110000000de737ab010000000a4cb800010000000653656e01000000041eb000010000000dbba763410000000a4cc5da11000000062e0d8a71000000041ebb14e1000000041eb00001000000000000000,0x40000,4⟩,
  ⟨⟨[0,0,1,1,7,7,11,7,159],⟨[0,1],[]⟩⟩,[(36005,.height 8),(10625,.vote 6 7),(18641,.gap 5 7),(17364,.both 6 7),(17364,.successor 7)],0x100000020e77884a10000001ce15c05a10000001fa02087210000001e38a8a4210000001ce15c05a100000018ffc316e10000001acc01108100000018ffb56e010000001c23589c8100000016ea656661000000148c060c2100000010aa7294210000001276b604810000000e95228c8100000010aa82f86100000010aa7d81a10000000de370544100000008553d6321000000063fed5b810000001c2379650100000016ea80b82100000018284de4d100000012bfd876c100000011fd859a410000000de36cafc10000000e4c2914e10000000a6a9026210000000de37d14010000000a6a9dcf01000000063ff84901000000042aa586010000000a6a902621000000042a9a9881000000042aa58601000000000000000,0x400000,4⟩,
  ⟨⟨[0,0,1,1,7,7,11,7,167],⟨[0,1],[]⟩⟩,[(4597,.height 4),(39313,.height 8),(758,.successor 3),(16777,.gap 4 7),(20616,.both 6 7),(17939,.successor 7)],0x1000000275676e1c10000002283e031c1000000253bd464c10000002308e939c1000000222d2129c10000001d85e4b0410000001f24d12e810000001caa2c148100000017e32c54c1000000131c1d4dc100000020a55eb8010000001a46a737c100000014b3c899810000000fecb92701000000138a02e341000000131c27e8c1000000098e1475c10000000fecc90f81000000072a8f990100000020a5583c010000001a469d1c4100000014b3c335810000000fecb46f810000001a46a51081000000157f92c1810000000fecbd46010000000bf18600410000000fecc45801000000072a8b8e010000000bf193420100000004c707b4010000000fecbd46010000000bf1860041000000072a86408100000004c6fd190100000004c707b401000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,11,7,175],⟨[0,1],[]⟩⟩,[(4582,.height 4),(39840,.height 8),(17230,.gap 4 7),(20319,.both 6 7),(18028,.successor 7)],0x10000002809ee00510000002313018e51000000259f04c9b1000000235d1c6af10000002313018e510000001e46cf70810000001fde573f110000001d40a87971000000180b1dbbb100000013807421b100000020ed0eec610000001ad09afae1000000150d2677110000001040608101000000140381e42100000013806d975100000009c0379cf1000000104056b17100000007502a1e6100000020ecfb4d410000001ad08aa0f1000000150d1d4ef1000000104058df910000001c447598f100000015f0748b9100000010bae9cdc10000000c304378f100000010404f100100000007502394010000000c303b4c0100000004e017b8010000000c304378f100000004e01e426100000004e017b801000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,11,7,183],⟨[0,1],[]⟩⟩,[(37664,.height 8),(6957,.vote 6 7),(4515,.successor 2),(761,.successor 3),(13200,.gap 4 7),(20709,.both 6 7),(16194,.successor 7)],0x100000022dbf824310000001f3d5758310000001fe3ee00610000001ee80940210000001ee6406c310000001a70d235410000001ab11609510000001938de317100000017fecb5b6100000013323e14610000001e0548bf2100000018158743f10000001598844f6100000010cbf7086100000010d7c4ab210000000f6a04ac3100000009992042210000000d49437a210000000732d936210000001dfd21df2100000018096d843100000014cb9b28710000000fff164b31000000188baafb110000001370483b310000000fff14eec10000000bff50eca10000000d492f20010000000732c8ee010000000a26184e0100000004cc85f4010000000732c9bf1100000004cc879621000000000000000,0x0,4⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated15 : group15.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group16 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,7,191],⟨[0,1],[]⟩⟩,[(37460,.height 8),(10561,.vote 6 7),(3954,.nested 2 3),(12069,.gap 4 7),(20449,.both 6 7),(15507,.successor 7)],0x100000022feb153710000001eeb3c14f100000020b174e1c10000001f3ee908810000001fcd7c00f10000001b3b5721410000001ccbdae3d10000001aadc6f07100000017504f08c100000013a0750ec10000001ccad81da10000001839b6059100000014dc3e1de1000000112c6423e1000000116b0c22a1000000105034eb7100000009d04003810000000d2f7e0101000000075c2f18a10000001cb2e75091000000181e4aa131000000142048e211000000105b1de37100000017e71dac110000001380cf36710000000ff435e0b10000000c445496810000000d2f904981000000075c3db9010000000a0ed5b70100000004e829260100000004e81a85a1000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,11,7,207],⟨[0,1],[]⟩⟩,[(1136,.height 4),(41206,.height 8),(20850,.gap 4 7),(17589,.nested 5 7),(19219,.successor 7)],0x100000026c48e5721000000220924452100000022092445210000001ff164c7e1000000244f8467a10000001f941a55a10000001f941a55a10000001d7c5ad861000000161d4ac58100000013a840d601000000161d471c0100000013a83d2c810000000c492e040100000009d42414810000001d1f1066210000001b0750e8e100000010618e6a41000000106188ec01000000075f1a25010000001d7c8320e10000001b077587e100000013a861cb8100000010619f814100000013a85e220100000010619a030100000009d4366401000000075f28cb01000000161d53ed410000000c493641610000000c4931ad8100000004ea1b32010000000c4923f1e100000004ea10358100000004ea0c8c01000000000000000,0x80,4⟩,
  ⟨⟨[0,0,1,1,7,7,11,7,223],⟨[0,1],[]⟩⟩,[(35506,.height 8),(5954,.vote 5 7),(20841,.vote 6 7),(2193,.gap 4 7),(22940,.gap 5 7),(12566,.successor 7)],0x100000023f5241d010000001ffd4e67010000001ffd4e67010000001d6cfcd3010000002035d598010000001c39d192010000001c44455a0100000019b3f3c60100000019a2fc830100000015ca90cb0100000012ae4923010000000ffe9fe0810000000f61c4d9010000000cd17a9801000000182d144c01000000159cc2b80100000011f21dc0010000000ade0f080100000007b0e61601000000184c944301000000159ce3ad8100000014828ca00100000011177530010000000d8dd1ed010000000ade2157810000000a4146500100000007b0f4bc0100000011a9db37010000000cd197e401000000082e70c2010000000520a328010000000520a32801000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,11,7,239],⟨[0,1],[]⟩⟩,[(47855,.height 8),(1683,.vote 6 7),(33642,.gap 4 7),(16821,.successor 7)],0x10000002c7576c901000000271c524c01000000271c524c0100000023a46e7e0100000028e57fa681000000238c5b2981000000238c5b29810000002014775b81000000152fa42601000000119fad0381000000202c8ab0010000001c9c938d8100000011b7c058010000000e27c935810000001fcc3d5e010000001c545990010000000ddf8f380100000017ff1cb8010000000a67ab6a010000001fcc3d5e010000001c5459900100000011577306010000000ddf8f38010000001c5459900100000017ff1cb8010000000ddf8f38010000000a67ab6a0100000017ff1cb8010000000a67ab6a010000001211fcee0100000006efc79c01000000078502bc01000000000000000,0x0,3⟩,
  ⟨⟨[0,0,1,1,7,7,11,7,255],⟨[0,1],[]⟩⟩,[(32184,.height 8),(55671,.vote 6 7),(8097,.gap 4 7),(4049,.successor 7)],0x1000000229c7a78810000001f03afd0810000001f03b0ca810000001bdebf5c810000001f03addc810000001b6ae2b7810000001b6ae3f0010000001845f10b010000001602cc8b8100000012ddd2538100000018b9c8ce010000001520fa7c8100000012ddd5fd010000000fb8dbc5010000001594bff001000000126fcd0b010000000c93dde3810000000ed7026301000000096ee7550100000016087e1081000000126fb712010000000fb8be79010000000c93cb9401000000126fb712010000000ed6f013810000000c93cb9401000000096ed8af010000000ed6f01381000000096ed8af010000000b3e2915010000000649e5ca01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,11,9],⟨[0,1],[]⟩⟩,[(7378,.height 7),(29870,.vote 1 2),(42574,.vote 2 3),(13852,.vote 6 7),(1067,.nested 4 5),(673,.both 5 6),(2908,.nested 6 7),(1678,.slope 5 6)],0x10000000635de64910000000562c84e9100000004e1a8c821000000040b054b01000000044852da610000000361da5b3100000004293fbda1000000034bd3468100000002e07a04810000000240b7948100000003c9dabe810000000330ce472100000002c5760fd1000000024bda37a1000000027f4a5f9100000002572b3ac1000000019860e341000000019869390100000000ffc6840100000001425c166100000000dbc6d93100000000eb0626d1000000008d7cf1b0fffffffff4dd5ce100000000bec62ca1000000004c4d2fa100000000f8fd619100000000bec62ca1000000004c4d2fa1000000004c515a81000000000000000,0x20722030e6360cb04160270000000001403008000081d88b0e62c19c282c4127000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated16 : group16.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group17 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,11],⟨[0,1],[]⟩⟩,[(6245,.height 7),(30128,.vote 1 2),(44994,.vote 2 3),(243,.vote 4 5),(16961,.vote 6 7),(251,.nested 4 5),(471,.both 5 6),(647,.nested 6 7),(60,.slope 5 6)],0x100000005cfa6c1e1000000051cfb02e10000000466218af100000003b7a384e100000003b61dca410000000309104a3100000003b21139010000000307ccdee10000000366cd08c100000002bff05c01000000036f35c5b100000002c85f756100000003305ff4f10000000292839de100000001a1119251000000019a3bdb210000000164534ac1000000016439d901000000014051f4010000000062a63301000000005134fae100000000288dd791000000002cc892710000000011dfb5e100000000425d4c510000000035f54941000000001200ab610000000011f3f281000000000000000,0xa0710cc18330ec6c1bf2360b0823b2c0da8c00a000001411806015040803000503d876260ec3b1b1071c0ec6c41ac6c418036a34a2c157bf6000a00040000,13⟩,
  ⟨⟨[0,0,1,1,7,7,11,13],⟨[0,1],[2]⟩⟩,[(37915,.vote 1 2),(31261,.vote 2 3),(2643,.vote 4 5),(5937,.vote 6 7),(2192,.nested 4 5),(4595,.both 5 6),(6519,.both 6 7),(8938,.late 2 8)],0x10000000793f8b1d1000000069440d3d1000000060add461100000005ade04241000000064a189d2100000005c8374c910000000552a9636100000004ff56000100000003a5bfd8010000000326a8995100000003a5afbfb100000003269b2fc1000000023facf03100000001e8803b0100000003bcf590c1000000031b562ae1000000019352f5510000000193458bb100000000a5d5516100000003107f3e3100000003101683810000000188134de1000000018805e451000000009cd5984100000001d66f9dc1000000009cd372e1000000009cc8b801000000000000000,0x6021000000000006018400000,7⟩,
  ⟨⟨[0,0,1,1,7,7,11,13],⟨[0,1,2],[]⟩⟩,[(5764,.height 7),(31568,.vote 1 2),(44623,.vote 2 3),(345,.vote 4 5),(16909,.vote 6 7),(131,.nested 4 5),(274,.both 5 6),(388,.both 6 7)],0x100000004a349a50100000003fc843a510000000359780d0100000003f36ea901000000034fea3ce10000000358130dc100000002b5412141000000032f56ef01000000028fcf5a81000000032f764261000000028fea3441000000030eaadfa10000000273ce28c100000002034fe5210000000163fe4d410000000147eb35010000000147fd1b8100000001353fbe810000000036e11231000000002eaf04f100000000174d80c1000000001758b0d100000000094eabc1000000001c0a2501000000000955bb4100000000095eae81000000000000000,0xa0730d8b0661cc661076f61b020a62c1dd18e5d9e62dd18448528e1005400000281986c183b0d8b06f0360c1b1620c3f310864a801c080800002,28⟩,
  ⟨⟨[0,0,1,1,7,7,11,15],⟨[0,1],[2]⟩⟩,[(30602,.vote 1 2),(34967,.vote 2 3),(2628,.vote 4 5),(8318,.vote 6 7),(2141,.nested 4 5),(4487,.both 5 6),(6366,.both 6 7),(10491,.late 2 8)],0x10000000960cfe6510000000834a985510000000748c5894100000006f1bf3d810000000750f8f8e100000006dce7ca11000000064494185100000005f6a5b25100000004be65d931000000040fdc13c100000004be6fdb61000000040fe46ae1000000032e58283100000002a6c70da10000000456f609f10000000386b4a6c10000000207e5ca210000000207ee21510000000106ced2c100000002fda5e171000000017ed704e1000000017edf5c01000000009929682100000001cb5b4c4100000000991c3561000000009922e181000000000000000,0xc04200888400000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,15],⟨[0,1,2],[3]⟩⟩,[(27849,.vote 1 2),(40750,.vote 2 3),(2177,.vote 4 5),(8595,.vote 6 7),(1800,.nested 4 5),(3773,.both 5 6),(5353,.both 6 7),(9702,.late 3 8)],0x100000007c7acaea100000006ccbc4bb1000000067a9beb2100000006bd24b1d1000000064fe3dcf100000005db765701000000058e46350100000004944fc70100000003e85ab6a1000000049448d85100000003e854efc1000000032ab3c6d1000000029f84f70100000003fe5b1f3100000003360c841100000001f429473100000001f4238041000000010f5d6aa10000000283d469010000000141f12c110000000141eb65310000000080ca21c100000001824632410000000080c39b210000000080befc01000000000000000,0x1802100086022010008000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated17 : group17.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group18 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,15],⟨[0,1,2,3],[]⟩⟩,[(3138,.height 7),(63746,.vote 1 2),(24001,.vote 2 3),(915,.vote 4 5),(6211,.vote 6 7),(328,.nested 4 5),(687,.both 5 6),(974,.both 6 7)],0x100000002677ab091000000021362eb610000000251b1ece100000001fb68b171000000020bce150100000001bb5b9a2100000001a9d7f501000000015d8b91c100000001a9f1dfb1000000015da1c8a10000000157d55db100000001174034a10000000140dd905100000000f522f7e100000000aec8cb8100000000aed79ac1000000007febe2c100000000752a00d1000000003a8c9c61000000003a95dde10000000017686f21000000004652c4c100000000176e7461000000001775dc01000000000000000,0x2019a61e070008321908383e002001001000,11⟩,
  ⟨⟨[0,0,1,1,7,7,11,23,2],⟨[0,1],[]⟩⟩,[(10886,.height 8),(16256,.vote 4 5),(20735,.vote 5 6),(15555,.vote 6 7),(19136,.vote 7 8),(344,.successor 3),(228,.successor 4),(3159,.both 5 6),(6206,.both 6 7),(7495,.nested 7 8)],0x10000000e8c7bb4810000000d294409410000000cbe0c86c10000000bbf87cfb10000000cc5ee0a010000000c0645f3010000000b73ab84610000000a9c87536100000008b76555d10000000794600d61000000067143aef1000000054e3aa2c100000005af40cb31000000048c36b6a10000000656f8cff1000000054e41036100000003ca2dad4100000003081ef221000000024618f541000000042b367f4100000003ca3baa810000000286cb5ec100000001e51c202100000001e5198b3100000000c208da01000000099f422b81000000089d0eed4100000007945720b100000007db15440100000006d25b1161000000054e3d80d1000000048c3ca56100000003692046f100000002a71ba7c1000000030821d03100000002461c28a100000003afd92621000000030825c69100000001e5178c41000000012308d12100000000c207414100000002a7241c71000000024626e1a100000001230fad1100000000c20da62100000000c20b9561000000000000000,0x24a200200000000000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,11,23,3],⟨[0,1],[]⟩⟩,[(10111,.height 8),(19578,.vote 4 5),(21207,.vote 5 6),(16609,.vote 6 7),(16304,.vote 7 8),(320,.successor 3),(212,.successor 4),(2934,.both 5 6),(5764,.both 6 7),(6961,.nested 7 8)],0x10000000d1fc98d410000000c397419010000000bd5e027810000000ae97765210000000bdd0080f10000000b2affa0c10000000aa2d6e50100000009db0807c100000008188d35e1000000070a280e4100000005fbeb50e100000004ed8dd6410000000547a8182100000004394d264100000005e3724eb100000004ed94e4d100000003851e653100000002d0e74c81000000021cabae0100000003df4ca5d1000000038518f0510000000258c9c98100000001c28faed100000001c29604b100000000b43e940100000007fffca101000000070a1f3721000000074ba772c10000000655cf23c100000004ed739be100000004392dbe41000000032af100e10000000276b2d04100000002d0cd1221000000021c916a41000000036c9891c100000002d0da71e100000001c281f331000000010e4ada8100000000b42e86010000000276d0c6e1000000021ca22c41000000010e58c32100000000b4345e4100000000b4396fc1000000000000000,0x249480240000000000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated18 : group18.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group19 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,23,5],⟨[0,1],[]⟩⟩,[(8943,.height 8),(24447,.vote 4 5),(21992,.vote 5 6),(17390,.vote 6 7),(12909,.vote 7 8),(283,.successor 3),(187,.successor 4),(2595,.both 5 6),(5098,.both 6 7),(6157,.nested 7 8)],0x10000000b6fbaafc10000000a77f6f3c10000000ad00a8f4100000009a6da1bf10000000a7e433ec10000000988beab4100000009c07787a100000008b7a5f5e100000007293ed391000000063a12f261000000054ae9b431000000045bcb3e0100000004ab993ef100000003bc75a2a100000004dd3b4a91000000045bd3b8c1000000031d0ef9c1000000027d9edb6100000001de3ef3c1000000036cc0f9a1000000031cfb29e100000002135da4c1000000018e8007e1000000018e857811000000009f6a8c0100000007138b4741000000063a1019f10000000653ad85a1000000059a9139e1000000045bdf5d9100000003bc68c26100000002cd3f8431000000022dd65401000000027da454f100000001de35fea1000000027d950f91000000018e849bc100000000ef147d61000000009f69dbc1000000022decdc7100000001de2b2f2100000000ef1baf91000000009f624721000000009f66a0e1000000000000000,0x2737580098020000448610004000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,11,23,7],⟨[0,1],[]⟩⟩,[(7956,.height 8),(24091,.vote 4 5),(22344,.vote 5 6),(18530,.vote 6 7),(14622,.vote 7 8),(247,.successor 3),(2263,.both 5 6),(4446,.both 6 7),(5500,.nested 7 8)],0x10000000a4f9febc100000009731184c100000009731184c100000008b479fe71000000095fad50a100000008984865c1000000087c1115a100000007d9b761610000000686e6c71100000005ac312de100000004acfde07100000003dbaeb5810000000446a0baf1000000036bf825a10000000453a36e7100000003da91c22100000002d233a22100000002392a676100000001b6c102c100000002fe89acc100000002b8e9cb0100000001d1aef4c1000000015d691021000000015d6d12b1000000008c88900100000005af8ae671000000051b0c9161000000040e803f11000000037a0eede1000000027adba07100000001efd0bd81000000025ac2c2f100000001c65e75a1000000023559bcd10000000172de3a2100000000d9d4ff61000000009dafe2c100000001e698a57100000001a0ff45a100000000d08b0c11000000008afeb021000000008b01e561000000000000000,0x471b5384041080080000890c200040000000000000000000000000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated19 : group19.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group20 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,23,9],⟨[0,1],[]⟩⟩,[(1608,.height 5),(1608,.height 6),(4729,.height 8),(8502,.vote 1 2),(51528,.vote 2 3),(3345,.vote 4 5),(15695,.vote 6 7),(11375,.vote 7 8),(1608,.both 7 8)],0x100000008c5c1868100000007e2729b81000000071a700c81000000063570504100000006f4e2cac1000000060e323d41000000063c33954100000005558307c1000000053885da810000000465ad430100000004800ea18100000003ce22b1010000000402e74e01000000034d99bb010000000440d12241000000038821ecc100000002bdd969c1000000025cc4460100000001d5780b0100000002d5763811000000022a0da08100000001de9d4241000000015ab2a9c1000000015ab2a9c100000000b9590b01000000036d7b2a8100000002e377228100000003013b13810000000277370b8100000001dcf59c8100000001456b0a8100000001218e9a0100000001cf6f128100000001736c628100000000ee7ace41000000008d65aa810000000062c5f50100000000e606b801000000005c02b001000000005c02b001000000000000000,0x5c10041430c602418048010a04868c420c008c04c91804800230000022400001804a48601200020c0000000c4d0000000000000c4d80000000000000000000200000000000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated20 : group20.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group21 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,23,11],⟨[0,1],[]⟩⟩,[(1068,.height 5),(1068,.height 6),(5230,.height 8),(38350,.vote 2 3),(8189,.vote 4 5),(5956,.vote 5 6),(20482,.vote 6 7),(18590,.vote 7 8),(1068,.both 7 8)],0x10000000941625301000000086ea42101000000086ea42101000000079be5ef0100000008950eac2100000007c5aee1c100000007c131024100000006f0b1c00100000005f6698b010000000546b77c8100000004db5422410000000429632401000000044c6f478100000003983f59810000000448d82241000000039269448100000002de39568100000002bc8568810000000226e3be8100000002ca9b6f01000000021478d46100000002004075c1000000016cddbb81000000016cddbb8100000000f2a4ab81000000028f25328100000002337a6681000000017c24ce8100000000d822cbc100000000c05157010000000133cd97c100000000f6b10fc1000000009e64ab61000000005de9bbc100000000419a678100000000b7559801000000003d1c8801000000003d1c8801000000000000000,0x621213085188080000100348312000c00400008059820000004000000000000c00b984600000041800000000042cc000000000000613700000000000000000000000080000000000000000000000000000000000000000,8⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated21 : group21.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group22 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,23,13],⟨[0,1],[]⟩⟩,[(900,.height 5),(900,.height 6),(3992,.height 8),(27467,.vote 1 2),(16247,.vote 4 5),(17032,.vote 5 6),(16800,.vote 6 7),(15762,.vote 7 8),(900,.both 7 8)],0x1000000073234fb01000000068c7f1b01000000068c7f1b0100000005e6c93b010000000751a244c100000006063684c10000000609ff83410000000562652401000000049b5d7b01000000041330658100000003b8b186c1000000032e9ff201000000034c28bc8100000002c032a88100000003513af44100000002c7295f81000000023b334b810000000212eacb8100000001a0b48381000000022ea1470100000001a301ee21000000018c06ef41000000011bb52681000000011bb5268100000000b4b5f681000000022816b78100000001dad753810000000140588b8100000000b623134100000000a210c50100000000cfe2df4100000000857a3a21000000004f23e3410000000037489681000000009a7ec80100000000337f980100000000337f9801000000000000000,0x240b0b0e3c0c208000501208918a000004000000000000000000000000000000000000000080198e1200020005200000000000000000000000000000000000000000000000484879c783084000201208c10800001000000000000000000000000000000000000040000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated22 : group22.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group23 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,23,15],⟨[0,1],[]⟩⟩,[(653,.height 5),(653,.height 6),(3890,.height 8),(26815,.vote 1 2),(15961,.vote 4 5),(17183,.vote 5 6),(17285,.vote 6 7),(16907,.vote 7 8),(653,.both 7 8)],0x100000006aa2b63c1000000061582bfc1000000061582bfc10000000580da1bc100000006c0f8b1710000000597a769710000000597a7697100000005045e4d01000000045788d3c100000003d84df5e10000000396a51bf100000003160ab681000000032b787ca100000002a97e8fa10000000312b933d100000002921ece61000000021024e161000000020f57cd6100000001a00c976100000001f76598910000000176cb332100000001749e97910000000106b2e9210000000106b2e92100000000bbf80d210000000158860b6100000000e86dc161000000008426889100000000759668410000000096d53f910000000060d865e100000000396bac9100000000281c7d210000000070184a0100000000255d6e0100000000255d6e01000000000000000,0x90240ae1c781841000024009010c8692000000100000000000004400000000000000000000000000000000000000000000002400ce38240000400024c000000000000000000000000000000000000000000000000000000000009249090d39e3c0c10400004802404121890000200080000000000090000000000000000000000000000000002409104000000000000000000000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,7,7,11,23,23],⟨[0,1],[2]⟩⟩,[(18133,.vote 4 5),(23745,.vote 5 6),(16827,.vote 6 7),(11883,.vote 7 8),(365,.successor 3),(3351,.both 5 6),(6584,.both 6 7),(7758,.nested 7 8),(11355,.late 2 9)],0x10000000e6e9cf1410000000d342fc7410000000c85a530210000000bebebe0f10000000c405cf1b10000000bff737b610000000b272045e10000000ab72df3e1000000093f344d91000000080a731e21000000057afa7331000000048b8bb1610000000607d15a3100000004d30ce86100000005f77e559100000005162af94100000004052960b100000002aca7a90100000002697d8001000000046c38676100000004054e622100000002ae2fcb410000000202a475710000000202938a3100000000cdd26e0100000005a1015e9100000004d3296621000000033770d9310000000269959e6100000002029b4db100000000cdd8a40100000002d08b209100000002699f7a210000000134d33f3100000000cde4566100000000cdd6cd61000000000000000,0x1491400000000000000000000000000000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated23 : group23.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group24 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,23,23],⟨[0,1,2],[3]⟩⟩,[(23551,.vote 4 5),(23780,.vote 5 6),(16804,.vote 6 7),(10233,.vote 7 8),(318,.successor 3),(2920,.both 5 6),(5737,.both 6 7),(6760,.nested 7 8),(9895,.late 3 9)],0x10000000b819710810000000ae97da8e10000000a6388be010000000aad23bb510000000a7491ee1100000009b80fe0d10000000956817cc1000000080edc67010000000701d0e82100000004c6a8302100000003f602c7f100000005415b676100000004344baae1000000053325a111000000046ec8bb910000000380e13f810000000254af7c51000000021a23b6a100000003da9ad8910000000380f1e6d10000000255f6ffc100000001c07c6e0100000001c0702bc100000000b362da0100000004e79f9201000000043445802100000002cd816c61000000021a231ce100000001c06a1e8100000000b35e02a10000000273d688d1000000021a2b7841000000010d1665d100000000b36717a100000000b35d4901000000000000000,0x209300100000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,23,23],⟨[0,1,2,3],[]⟩⟩,[(1267,.height 8),(50035,.vote 1 2),(15828,.vote 2 3),(8734,.vote 3 4),(7264,.vote 4 5),(6982,.vote 5 6),(4961,.vote 6 7),(3656,.vote 7 8),(47,.both 3 4),(240,.both 5 6),(448,.both 6 7),(538,.nested 7 8)],0x100000001b2d68a91000000019330de2100000001b2d83431000000016d091c31000000016a245e31000000014949b1610000000122fc274100000000ff60db0100000000cb0d47d100000000ad79894100000000cd028be100000000a965960100000000c1a092b100000000a546f6e1000000008d1ff44100000000724eb8e100000000622857010000000072f09cf1000000006b8ef601000000004eb06dc10000000046a2e901000000004691eb010000000029b6b601000000006745f4410000000058860301000000003b030ee1000000002c4174010000000024d72d41000000000ebaeb010000000033b7bdc1000000002c55420100000000162fc361000000000ecb9e01000000000ebe0601000000000000000,0x3fc353b0ed4f1eed1f04839fff1788ff3ffe0fe8fff7c3400e161f4770f70f17bc3ee1e5f787dcf2fbc3e1f73c783f950d1208c0040c06768e3b69e021ff9ffc3f15b513391d13003470001c8961880080005a01c0c3e8ce1dc3c5ef0f70f2fbc3ee797de1f0fb9e3c1f90100e0000000002d0587d838670f167879c3cbcf0f73cbde1f0fb9e3c1f202446482400000000b905c273ca78673cb9e1e73cbcf3e1ee78f07920198db360a61200100002e60bc273ca78673cb9ce672e73c78392014c512490918a42000000b9b2bc273ca73339673c78324126359608c200000011a5671c48080080000001f000000669b3b69e001fe7ff91f88351a5208901090120300d3000856d4b61c4000000003500021514494911209002040000020020000000000000000002,19⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated24 : group24.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group25 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,23,31],⟨[0,1],[2]⟩⟩,[(26062,.vote 4 5),(23375,.vote 5 6),(18156,.vote 6 7),(8117,.vote 7 8),(2711,.both 5 6),(5050,.both 6 7),(7070,.both 7 8),(9460,.late 2 9)],0x10000000b3e7399410000000a2fcc7d41000000099e62d5c10000000926d8caf10000000a2426b52100000009e3bea2c10000000931b105a100000008ca78f5a100000006fe23bf9100000006811ff4a1000000049cf3287100000003ec2dfc4100000004a275953100000003e711d7e10000000502f60ae1000000043cedb191000000034095835100000002495bb8a100000001f38a788100000003bd71f7a100000003407840b1000000020852c44100000001a036827100000001a0459da100000000a67dc0c100000003e728f1a100000001f39895a100000001a05b217100000000a68ef70100000001f37c0ca100000000a67aa7a100000000a686bd61000000000000000,0x880848002900000000000000000000000000000000000010400000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,23,31],⟨[0,1,2],[3]⟩⟩,[(27635,.vote 4 5),(23512,.vote 5 6),(18504,.vote 6 7),(8501,.vote 7 8),(2434,.both 5 6),(4535,.both 6 7),(6348,.both 7 8),(8532,.late 3 9)],0x100000009328a0d0100000008af64218100000008438e1ca1000000092759695100000008ed2a02b1000000084cb4d89100000007ef86730100000006511d0d6100000005dfc62521000000042d046101000000038d34ea510000000430e6b34100000003878de8e10000000486e9e6e100000003d40a258100000002f0f24fe10000000212f77fb100000001c4d88fe10000000361c9d35100000002ee4c2c0100000001d716621100000001787f0c2100000001787924710000000097aad38100000003811ad72100000001c08d6e610000000175c73f21000000009582e8e100000001c0921c810000000095879ca1000000009582e341000000000000000,0x220084840024984000200000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated25 : group25.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group26 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,23,31],⟨[0,1,2,3],[]⟩⟩,[(1914,.height 8),(63179,.vote 1 2),(18739,.vote 2 3),(2242,.vote 4 5),(2010,.vote 5 6),(5954,.vote 6 7),(4463,.vote 7 8),(274,.both 5 6),(510,.both 6 7),(714,.both 7 8)],0x10000000250774501000000021a4837a100000002810969a1000000022d5e0ae1000000022a11f0e100000001f588f08100000001ab9c1a61000000018390b9410000000152a8f5e10000000125634ae10000000137ca2821000000010971f0c1000000012e96a8a100000000ff281f4100000000d2a5dd4100000000c43fc0e100000000a027d58100000000c7b0ae610000000098a040e1000000008f344921000000006945204100000000695436c10000000047aadc410000000064e548410000000032715c01000000002a107cd10000000010d21d0100000000326ef1410000000010cd22010000000010d4ad41000000000000000,0x646042c18c5c717038981c0f020c1860483000480010180440640c06300110c000040c0e338000000001000000000100a008088120802402000442000000090000000000000,11⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated26 : group26.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group27 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,23,39],⟨[0,1],[]⟩⟩,[(354,.height 6),(3428,.height 8),(23423,.vote 1 2),(4637,.vote 3 4),(23157,.vote 4 5),(18717,.vote 5 6),(15407,.vote 6 7),(10527,.vote 7 8),(19,.nested 4 5),(330,.both 7 8)],0x100000005b6d5e9c1000000054aa1b7c1000000054aa1b7c100000004ded5e481000000054aa1b7c100000004723953c100000004723953c1000000040627ec01000000039a730a31000000032d79f3810000000325c04d6100000002b82c820100000002c25c13810000000254c495410000000292199581000000023028f3c100000001cdf6706100000001dd04eb4100000001799598c10000000146474221000000013c267c2100000000e54c064100000000db2b40410000000109829e2100000000b2a82841000000005b1fac610000000046dff52100000000510f86a1000000003ccc1c81000000001e6086a10000000014454841000000001e6252010000000014418c01000000000000000,0xbcfe7a6561c000029388c98e030232648708c98e028819381c3834640000180000000010644000e0000010000000000000000000000000000000000000000003c4ac6000031b77761bc11076b928bae145c00d868c00000001000000000000000000000002000000000000000010b3ff8cae1c0410014981931c83020d3381c06a6390500d4c0e1c81a310000068400001064400000000120000801000000000000c880000d0019040000000000000000000000000000,17⟩,
  ⟨⟨[0,0,1,1,7,7,11,23,47],⟨[0,1],[2]⟩⟩,[(41099,.vote 4 5),(22111,.vote 5 6),(15296,.vote 6 7),(613,.vote 7 8),(293,.nested 4 5),(146,.successor 5),(4982,.both 6 7),(9965,.late 2 8),(5495,.late 2 9)],0x100000011cc6e2ed100000010121dc2d10000000f1176c0410000000e5e132c910000000f0235ac310000000e80a932e10000000d7e1145a10000000cc224a6c10000000adce6a911000000092c043781000000087e21f2b100000006c7fe53d100000007e5143291000000062ef11c910000000686b4e1a10000000561338d61000000040dba2fa1000000041f572241000000031780173100000005dff5151100000004c81d2e61000000041a37b45100000002fd1f293100000001cb0d17010000000132127e01000000042f3d49a10000000396309b4100000001cb20b26100000001321515c10000000132066fc1000000000000000,0x6000000800000080000000000000000200000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated27 : group27.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group28 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,23,47],⟨[0,1,2],[3]⟩⟩,[(36470,.vote 4 5),(23460,.vote 5 6),(17937,.vote 6 7),(3556,.vote 7 8),(261,.nested 4 5),(130,.successor 5),(4432,.both 6 7),(8865,.late 3 8),(4889,.late 3 9)],0x10000000f4e7b93c10000000e6a27cdf10000000dca9053810000000e5c95a6910000000de954a8c10000000d03461b010000000c5c1787810000000aac619c01000000092b450e010000000890ab9581000000070adec7c100000007e78f18010000000661c5f00100000005ce6326c100000004c944d68100000003b8f6c50100000004414180810000000330ec1c010000000539f9b8010000000441034e0100000003a653f30100000002a8b0ef01000000019869390100000001104fea0100000003b90aed010000000330d63201000000019879b78100000001104c480100000001103da201000000000000000,0xc20081820000008000000000000010000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,23,47],⟨[0,1,2,3],[]⟩⟩,[(435,.height 6),(435,.height 7),(1586,.height 8),(58288,.vote 1 2),(7627,.vote 2 3),(1386,.vote 3 4),(9699,.vote 4 5),(8237,.vote 5 6),(7897,.vote 6 7),(4410,.vote 7 8)],0x100000003282e880100000002f5bdef010000000346cb720100000002ba42e20100000002ba42e2010000000273fe9a01000000022dba520100000001e7760a0100000001db0401010000000194bfb90100000001a131c201000000015aed7a01000000016f699e010000000135975f0100000000fbc52001000000010837290100000000ce64ea0100000001002d0e0100000000c65acf0100000000c65acf01000000008c889001000000008820a201000000005ac06c0100000000571e3f01000000004aac36010000000025561b010000000018e412010000000018e41201000000000000000,0x116199c3b8787dc3c3000001260c0900520c02000006265787395e8e70f0fb31800000c66b9ce2e735ce71738787a4601022400c7396e72b8b9caf0e670e0c332063304000632b01010600000000000000000,12⟩,
  ⟨⟨[0,0,1,1,7,7,11,23,55],⟨[0,1],[2]⟩⟩,[(31464,.vote 4 5),(24033,.vote 5 6),(19468,.vote 6 7),(5379,.vote 7 8),(229,.both 3 4),(229,.successor 5),(3350,.both 6 7),(6241,.both 7 8),(9607,.late 2 9)],0x10000000cb00225d10000000b9da1a7e10000000aeeffba510000000a980961910000000ac60745d10000000a7ce0fe3100000009db1e12d100000009708f9661000000087063eca1000000073bcaae8100000006101bc7710000000502d9952100000006072a992100000004d28b9761000000040ebca09100000003694ec2a100000002d00cf03100000002e849a9410000000269420ca1000000039ddbbf010000000337069e3100000002addaf5c100000002026853b1000000013494ecd100000000cdbf95a100000003370c0d7100000002694cd68100000000cdc2e1610000000134a4da0100000000cdc713c1000000000000000,0x80100c001000000000000000000000000000000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated28 : group28.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group29 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,23,55],⟨[0,1,2],[3]⟩⟩,[(28218,.vote 4 5),(25464,.vote 5 6),(21451,.vote 6 7),(7005,.vote 7 8),(208,.both 3 4),(116,.successor 5),(3044,.both 6 7),(5671,.both 7 8),(8822,.late 3 9)],0x10000000ab3ecdc510000000a1395b34100000009c010465100000009f000b7d100000009aca9c58100000009184154c100000008b391db4100000007cd6a72a100000006b25bb2c100000005ac97764100000004b2a62281000000059f2cb9c1000000048177846100000003ba7c16a1000000031ee1c5a100000002939b4d9100000002beb66a0100000002460008a1000000034e9393f100000002f1264ff1000000027f0a871100000001e09eae51000000011db251b100000000c583bf6100000002ebdf9bf10000000230ec464100000000baf889e1000000011872434100000000bafb3281000000000000000,0x2800101400008000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,23,55],⟨[0,1,2,3],[]⟩⟩,[(196,.height 6),(196,.height 7),(939,.height 8),(48580,.vote 1 2),(17340,.vote 2 3),(10068,.vote 3 4),(7992,.vote 4 5),(6513,.vote 5 6),(5215,.vote 6 7),(2961,.vote 7 8)],0x100000001cd65ad0100000001a751240100000001cd65ad0100000001813c9b0100000001813c9b01000000015b2812010000000135138901000000010eff0001000000010963740100000000e34eeb0100000000e8ea770100000000c2d5ee0100000000d27c470100000000b2034a0100000000918a4d01000000009725d9010000000076acdc0100000000723d9b01000000006ca20f010000000051c49e01000000004c29120100000000509853010000000035bae201000000002cdc60010000000021a54801000000000b3718010000000010d2a401000000000b371801000000000000000,0x486241d08060c00004981a60cb25164114068c260e01100006004586661c010132000000004ae1998604019020000031959259210404a02000001000000c00024241860000249880a46611801000000004241842400900801244000001000002,9⟩,
  ⟨⟨[0,0,1,1,7,7,11,23,63],⟨[0,1],[2]⟩⟩,[(28956,.vote 4 5),(24907,.vote 5 6),(21340,.vote 6 7),(5894,.vote 7 8),(223,.successor 5),(3259,.both 6 7),(6072,.both 7 8),(9348,.late 2 9)],0x10000000c356ecf810000000b29fc03810000000a9a4b16010000000a24ea84810000000a94bc9de10000000a472e9b3100000009a9c8d7d1000000093b42b14100000008014252810000000709e5a96100000005f62990e100000004f7f27cd100000005b65bcfa100000004b14a50a100000004058ae4f1000000035db706f100000002bcbfb76100000002e01aa8f10000000258aab0e100000003d17cd6c10000000320ccb23100000002957d60a100000001f4861111000000012c54768100000000c83b2901000000025898d5a100000000c8345ee100000000c83017e1000000000000000,0x2004080010000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,23,63],⟨[0,1,2],[3]⟩⟩,[(27099,.vote 4 5),(25699,.vote 5 6),(22605,.vote 6 7),(7940,.vote 7 8),(2872,.both 6 7),(5351,.both 7 8),(8434,.late 3 9)],0x10000000a30675a4100000009aec31181000000093f1ae44100000009a37d4a91000000095d4d4fc100000008cf94dc010000000865f6c441000000075c81f841000000067749ad41000000059ac903c100000004af86a341000000055753abe100000004660735e100000003a1ae35e100000003028ce7e10000000274b64a1100000002c0d98c41000000023e438921000000036e3919f100000002cce88131000000026e3f0fc100000001d52a06f10000000113de4db100000000c6ea57610000000211482fc100000000b06eda6100000000b06a7b01000000000000000,0x200040c0800000000000000000000000000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated29 : group29.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group30 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,23,63],⟨[0,1,2,3],[]⟩⟩,[(167,.height 6),(167,.height 7),(1115,.height 8),(57465,.vote 1 2),(17240,.vote 2 3),(5804,.vote 3 4),(5305,.vote 4 5),(4477,.vote 5 6),(5212,.vote 6 7),(3049,.vote 7 8)],0x100000001fe43710100000001d4cea60100000001fe43710100000001ab59db0100000001ab59db010000000181e510010000000158704501000000012efb7a01000000012a3455010000000100bf8a01000000010586af0100000000dc11e40100000000f26a1b0100000000cdbc750100000000a90ecf0100000000add5f4010000000089284e01000000009c44e2010000000077973c010000000077973c010000000052e99601000000005fb38301000000003fcd0201000000001caade0100000000098e4a0100000000098e4a01000000000000000,0x824869876186040000060222604830919008300000c04c24c3330c9870380001149299932ccc326181c00000112b31649b3164964c60c00022282000002228200000c0004040100000309210180000203090100001000080010000000002,11⟩,
  ⟨⟨[0,0,1,1,7,7,11,23,75],⟨[0,1],[]⟩⟩,[(1620,.height 7),(5207,.height 8),(16232,.vote 3 4),(29860,.vote 4 5),(38648,.vote 5 6),(6922,.vote 6 7),(1509,.both 5 6)],0x1000000088aa03ba100000007c74dcaa100000007c0f51c81000000070a5407c100000006ff38d7010000000640a8e8a1000000063a503a81000000057d5677a10000000478a1663100000003ea0039610000000319fd1211000000028503372100000002eba3d6110000000256a9fb2100000003a61d264100000003561cb07100000002cb129b410000000211b0960100000001e3575a010000000305d7863100000002a58f956100000001d58c6e11000000016eebcf2100000001e354c2410000000129f26a0100000001c91fc6410000000172c6a25100000000e7bc8d21000000008b0bb401000000005cb27801000000005cb12c21000000000000000,0x3ddbc0e9da6b0e3327805dae06476c8d11c000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,11,23,79],⟨[0,1],[]⟩⟩,[(1543,.height 7),(3189,.height 8),(28209,.vote 1 2),(11780,.vote 3 4),(21714,.vote 4 5),(25954,.vote 5 6),(6173,.vote 6 7),(1438,.both 5 6)],0x100000005f57781c1000000056e154dc1000000056809110100000004ecbf5681000000056e154dc1000000045f50e5c1000000045944a90100000003d7eeb1c100000003123d6f2100000002bd11d0410000000229920f6100000001ce5a33c100000001fd6cca6100000001a234eec1000000036a132be100000002bc92dc41000000021aa5a5210000000193343701000000015275820100000001b113472100000001880ced4100000000f48d2c6100000000c57a95c1000000015282327100000000b679de0100000001614388e100000000dcc7097100000000846fcf0100000000584a8a01000000005854b0c1000000000000000,0x3ddc01a76a638cc9e0168e06476c8d11c000020000000000000000000000000000000000000000003b5c05ac02001c0418000000000000000000000000000000003ddaf01daeda6968c33278769c0c976991a88e00000800000000000d300000000000000d302100000000000000000000000000000,9⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated30 : group30.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group31 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,23,95],⟨[0,1],[]⟩⟩,[(5,.height 7),(4615,.height 8),(26968,.vote 1 2),(9479,.vote 3 4),(22462,.vote 4 5),(27743,.vote 5 6),(5401,.vote 6 7),(3323,.vote 7 8),(5,.both 5 6)],0x100000006cb4ad9a100000006471cf5a1000000064717938100000005c2f473c100000006471cf5a1000000053ec12da1000000053ebbcb8100000004ba9349a100000004362def3100000003b22cbd6100000003e95aaf91000000032de31e21000000032dccc51100000002a9c6312100000002e277e1d1000000025e280fe100000001d9d2dbd1000000025d3c2f8100000001d90e4b810000000317d1d4310000000293f54161000000020fb9e811000000018bd7f3210000000108afca410000000108128a010000000000bdd5a10000000000493e0100000000004ea021000000000000000,0x360269801c2413446000400000000000000000000000000000001405000061180000000000000000000001ac04d28030901a918001000000000000000000000000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,11,23,111],⟨[0,1],[2]⟩⟩,[(25197,.vote 4 5),(42674,.vote 5 6),(1100,.late 2 8),(21053,.late 2 9),(9976,.slope 7 8)],0x100000013ce8151010000001154b3e60100000010002e8ba10000000edae67b0100000010e7f041010000001017c987010000000ec3442ca10000000d9dfc1c010000000bc18292010000000947b52701000000080acac8010000000590fd5d0100000006cde7bc0100000004541a51010000000bc18292010000000947b5270100000004541a510100000003172ff20100000001da4ce601000000076d7e3a01000000063093db0100000004f3a97c0100000003b6bf1d0100000003b6bf1d010000000279d4be0100000003b6a924010000000279c61801000000000000000,0x80000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,23,111],⟨[0,1,2],[]⟩⟩,[(68,.height 7),(3766,.height 8),(33410,.vote 1 2),(12424,.vote 3 4),(24461,.vote 4 5),(25446,.vote 5 6),(425,.vote 6 7)],0x1000000044ccea401000000044ccea40100000003df1d9601000000044ccea40100000003716c880100000003716c88010000000303bb7a0100000002960a6c010000000228595e0100000001bc9a5c01000000014ee94e0100000001baa85001000000014cf7420100000002960a6c010000000228595e01000000014cf7420100000000e138400100000000df46340100000002867a0c01000000021abb0a0100000001aefc080100000001433d060100000001433d060100000000d77e04010000000005d624010000000003e41801000000000000000,0x770404988e08b58134c000100000000f000000000000000000000000001d6cb582120c470306d604d49818200c2600060000000020005000000000028001002000000,9⟩,
  ⟨⟨[0,0,1,1,7,7,11,23,127],⟨[0,1],[2]⟩⟩,[(23422,.vote 4 5),(46909,.vote 5 6),(423,.late 2 8),(19638,.late 2 9),(9607,.slope 7 8)],0x100000011efaf31010000000fb1bc0a010000000e7d5ed4210000000d73c8e3010000000f4f3d70a10000000e92becd010000000d5e6197210000000c54cba6010000000a5353e501000000081560be01000000081560be0100000005d76d970100000005d76d970100000003997a70010000000a5353e501000000081560be0100000003997a700100000003997a7001000000015b87490100000006b9ef6e01000000059af23101000000047bf4f401000000035cf7b701000000035cf7b701000000023dfa7a01000000023debd401000000000000000,0x300000000000000000000000000000000000000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated31 : group31.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group32 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,23,127],⟨[0,1,2],[3]⟩⟩,[(27722,.vote 4 5),(43901,.vote 5 6),(1227,.vote 6 7),(18100,.late 3 9),(9050,.slope 7 8)],0x10000000e923af7010000000d7c0267810000000c8c629b010000000dd00ffea10000000d25fe56010000000c0fc5c6810000000b2025fa01000000091a4d9e0100000007147542010000000714754201000000050e9ce601000000050e9ce6010000000308c48a01000000091a4d9e0100000007147542010000000308c48a010000000308c48a010000000102ec2e010000000611891401000000050e9ce601000000040bb0b8010000000308c48a010000000308c48a010000000205d85c010000000205d85c01000000000000000,0xc100000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,23,127],⟨[0,1,2,3],[]⟩⟩,[(886,.height 7),(886,.height 8),(52530,.vote 1 2),(13608,.vote 2 3),(10333,.vote 3 4),(8682,.vote 4 5),(10239,.vote 5 6),(2835,.vote 6 7)],0x1000000022dabac0100000001faf92801000000022dabac0100000001c846a40100000001c846a40100000001959420010000000162e19c0100000001302f18010000000149885a0100000000fd7c940100000000fd7c940100000000caca10010000000116d5d60100000000e423520100000000a8fdb80100000000b170ce01000000007ebe4a010000000098178c01000000007ebe4a010000000065650801000000004c0bc601000000004c0bc6010000000032b284010000000032b28401000000000000000,0xd60002880000061180004006000280006000c804001d90018810000100000c0000000000000000000,9⟩,
  ⟨⟨[0,0,1,1,7,7,11,23,151],⟨[0,1],[]⟩⟩,[(11795,.height 8),(16708,.vote 4 5),(28076,.vote 5 6),(20653,.vote 6 7),(526,.successor 3),(2875,.successor 4),(4829,.both 5 6),(9486,.both 6 7),(5052,.successor 7)],0x10000000e9d5fb4410000000d5af715410000000d5af715410000000c56de1bd10000000d47aaa4910000000c326950810000000bf634eca10000000b2e4f392100000008dd0942b100000007b478242100000005f7a7655100000004cf0e564100000005633fd2d1000000043aac7861000000066788ca3100000005f7b93dc100000004182eca91000000027dd7c06100000001e9814bc100000006cece4f51000000063a895a1100000004627b01410000000355065fd1000000035514a3610000000181d66a01000000040e10be110000000379caaae100000001bcdd64f100000001289515e10000000128a07f21000000000000000,0x6ca505ac00800000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,23,159],⟨[0,1],[]⟩⟩,[(12094,.height 8),(16985,.vote 4 5),(28315,.vote 5 6),(20706,.vote 6 7),(2717,.successor 4),(5044,.both 5 6),(9397,.both 6 7),(4743,.successor 7)],0x10000000e91cfd3810000000d37ccb9810000000d37ccb9810000000c3620dcc10000000e0309a3d10000000cd69393510000000c99d786b10000000bb689b04100000008d16c2e41000000081518f5210000000607aae761000000050e9948b1000000056cbc31a10000000473acebe100000006c99fa95100000006447e1f91000000045292229100000002a2fdf2110000000208164721000000082e7d579100000006979d50b100000004c18a557100000003910db3c1000000039113922100000001a4a0aa0100000003a176c9c10000000135d0b2a10000000135d56481000000000000000,0xd21505200400000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,11,23,183],⟨[0,1],[]⟩⟩,[(10331,.height 8),(11186,.vote 4 5),(37539,.vote 5 6),(26291,.vote 6 7),(1459,.successor 2),(213,.successor 3),(2863,.successor 4),(217,.nested 4 5),(5789,.both 6 7),(4113,.successor 7)],0x10000000dd4ec58610000000cdd2fef610000000c1654f9310000000b85c22b910000000c94fad1310000000b85c2f6110000000ac67208f10000000a2e58984100000008da1ef8d1000000077f99d5a100000007b10516e10000000629aadeb1000000062e757d6100000004d0d7896100000004b8009851000000040c4a771100000002b80944e1000000031b0554110000000215aa8721000000060f934e910000000563cc72d1000000048b4f88c1000000036a01926100000002094744010000000163cbfc0100000002032428910000000157687921000000000000000,0xb3360b5801000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,23,191],⟨[0,1],[]⟩⟩,[(10288,.height 8),(12779,.vote 4 5),(36611,.vote 5 6),(26613,.vote 6 7),(1717,.nested 2 3),(2146,.successor 4),(5996,.both 6 7),(3851,.successor 7)],0x10000000d153998c10000000bfb29f4810000000b805abf010000000ac888a4010000000d6d1525010000000c3af385410000000ba6eca8410000000aca96b20100000008634d560100000007e9e45e8100000006b650458100000005c16e214100000005fe1656810000000509365981000000050944c74100000004510fcbc100000002e0b4e96100000002e0bbcdc1000000022888548100000006974243a100000005c14533c1000000048da76a210000000398cc98e100000002287dfd01000000017053fe0100000001704faf81000000000000000,0x1494cd6004000000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated32 : group32.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group33 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,23,223],⟨[0,1],[]⟩⟩,[(11511,.height 8),(18798,.vote 4 5),(23833,.vote 5 6),(30280,.vote 6 7),(398,.successor 3),(1554,.successor 4),(6493,.both 5 6),(4343,.both 6 7),(2789,.successor 7)],0x10000000dd6cb44c10000000c98d939c10000000c98d939c10000000b7e3e51510000000ced4581310000000bd1817a910000000ba3eeca110000000ab6e34de1000000086093a6310000000799321a41000000061b030d11000000055bf6f5510000000542e5e5b1000000047b7dd14100000009df6900810000000892ae101100000005e93f95a100000003e628e2b100000002eca09761000000066d752f6100000005a6152e21000000034fca8441000000028863fa8100000004626569e100000001f313ac01000000018ed70f21000000000000000,0x1102080020000000000000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,11,23,255],⟨[0,1],[]⟩⟩,[(11252,.height 8),(14575,.vote 4 5),(36611,.vote 5 6),(37562,.vote 6 7)],0x10000000f171150010000000dd52534010000000dd52534010000000c933918010000000dd52534010000000c933918010000000c933918010000000b514cfc010000000a0f60e00100000008cd74c40100000008cd74c401000000078b88a801000000078b88a80100000006499c8c0100000008cd74c401000000078b88a8010000000507b070010000000507b0700100000003c5c45401000000078b88a80100000006499c8c010000000507b0700100000003c5c4540100000003c5c454010000000283d83801000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,11,31,2],⟨[0,1],[]⟩⟩,[(11245,.height 8),(17651,.vote 4 5),(21377,.vote 5 6),(13539,.vote 6 7),(18738,.vote 7 8),(229,.successor 4),(3339,.both 5 6),(6221,.both 6 7),(7661,.nested 7 8)],0x10000000ea151af410000000d28cd22810000000cbb35b7010000000bbddb50b10000000d879a7c910000000cb63add710000000c206e92f10000000b372e9c2100000008b1acc1510000000802cb2dc100000006a7091391000000059b99485100000005bfb32df100000004ce72d44100000006b41a26c1000000059b9cbaf10000000401625a2100000003344ff3d100000002673494a1000000040183cbd10000000200be15c10000000200b9a05100000000cd140001000000096c4faf41000000085a5522810000000755ed50b1000000084e4cdd710000000735ca9c210000000516d2c15100000004ce7b2dc10000000372b9139100000002cdd3485100000002f1ed2df1000000026736d44100000003e652a05100000003345f34810000000200b05a2100000001339df3d100000000cd0c94a10000000267556fe100000000cd1dab0100000000cd1a19e1000000000000000,0x380000000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,11,31,3],⟨[0,1],[]⟩⟩,[(10582,.height 8),(19557,.vote 4 5),(21653,.vote 5 6),(13902,.vote 6 7),(17888,.vote 7 8),(215,.successor 4),(3142,.both 5 6),(5854,.both 6 7),(7209,.nested 7 8)],0x10000000d5d7889c10000000c6247ba810000000bfb2795010000000b0cb8e9a10000000cbb79c7610000000bf6713b610000000b697b73610000000a8df79941000000082e92b8610000000789fbc581000000064299ee210000000546f1c7a10000000569075b210000000485fc0101000000064eeebed10000000546f735f100000003c4fbf0010000000303f635a10000000242fc7e4100000003c50c49f100000001e286b8a100000001e281cbb100000000c1012e0100000007dc40a68100000006e7326ca100000007d0eabe6100000006c8f1b34100000004ca0d69610000000485f70d81000000033e95362100000002a36da6a100000002c5833a210000000242f8770100000003ab6ad8e10000000303f3e70100000001e278fd0100000001217342a100000000c0fa2241000000024308a6c100000000c104328100000000c10041c1000000000000000,0x1c008000000000000000000000000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated33 : group33.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group34 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,31,5],⟨[0,1],[]⟩⟩,[(9376,.height 8),(24578,.vote 4 5),(23207,.vote 5 6),(14426,.vote 6 7),(13864,.vote 7 8),(191,.successor 4),(2784,.both 5 6),(5187,.both 6 7),(6388,.nested 7 8)],0x10000000ba9bf9dc10000000a9d7fbdc10000000af8e14bc100000009ca4247c10000000b47eb7d010000000a3df7c4b10000000a77d343d10000000959f74741000000073fbdb3c100000006adeca461000000058bfc73e100000004acfe875100000004cb14d3c10000000401ed12a1000000053b79a87100000004acfc4b710000000356ef8f1100000002abf690710000000200f02ce100000003570ae33100000001ab7fbb1100000001ab7b410100000000aaf9880100000006f7081bc1000000061de5dbc100000006cb76d7d10000000603179f41000000043e5acfc1000000040206846100000002e01653e10000000256952b510000000274ab77c10000000201007aa100000002ac0d6a7100000001ab7fbb11000000010086bc7100000000aafd1ce100000002010f2dc100000000ab0640e100000000ab02ac01000000000000000,0x6c01004080024484200080000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,11,31,7],⟨[0,1],[]⟩⟩,[(8426,.height 8),(23483,.vote 4 5),(23371,.vote 5 6),(15876,.vote 6 7),(16465,.vote 7 8),(2375,.both 5 6),(4425,.both 6 7),(5579,.nested 7 8)],0x10000000aae0e750100000009bcfc970100000009bcfc970100000008f8d0b5f10000000a354b63310000000959ac7cb1000000093d1332b1000000088733f6a100000006bce10011000000062eaaf6c10000000508b4b8d10000000441fb10910000000480f14a3100000003c385be4100000004bec4f8e100000004353fbdd1000000031b306ba1000000027b552c1100000001ea43a12100000002eebe79b10000000182025c010000000181fe02b100000000a2e81a010000000578d426f10000000558ab74a100000003dfcc8b1100000003a30a8ec1000000027d1450d10000000207ceb5910000000246c4ef3100000001dacd70410000000250c8af810000000183ec2aa100000000e410eb1100000000a4736d2100000001b5b047610000000091e696010000000091e31b61000000000000000,0x330020101001224210000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,11,31,9],⟨[0,1],[]⟩⟩,[(11585,.height 8),(53165,.vote 2 3),(7173,.vote 4 5),(3949,.vote 6 7),(4204,.vote 7 8),(1948,.nested 2 3),(236,.successor 4),(3440,.both 5 6),(6408,.both 6 7),(7892,.nested 7 8)],0x10000000c0e036a010000000ad07f3c010000000a452a4a010000000915ad19010000000c117d0c110000000a6a5e096100000009eff2af01000000088ebec581000000070a78670100000006da229a8100000005c8732b0100000005ab2c028100000004e212bb0100000004c9e46b0100000007737af38100000005c726e68100000004207df041000000034d3b4e810000000279e3370100000003b6cdca810000000210343d41000000021046c50100000000d350ae010000000850f995c1000000071c3aa3410000000689ba04c100000005922e7241000000042055f2c100000002e381cc810000000279c33901000000048fe12881000000034d3572810000000210343d41000000013cf19b8100000000d341db010000000210314f4100000000d33f830100000000d34e5601000000000000000,0xc3028048820003800000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated34 : group34.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group35 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,31,11],⟨[0,1],[]⟩⟩,[(9855,.height 8),(53688,.vote 2 3),(6993,.vote 4 5),(1044,.vote 5 6),(6286,.vote 6 7),(6843,.vote 7 8),(200,.successor 4),(2926,.both 5 6),(5451,.both 6 7),(6714,.nested 7 8)],0x10000000b1f08d4310000000a0514a73100000009cce9b96100000008bf4c58e100000009c924e37100000008ef339a1100000008b24358b100000007e5d275e100000006ab5820d10000000624a6e461000000057481104100000004ea2e001100000004a9e8c8a100000004367dd86100000005e0099da100000004ea2d63810000000382bbdb8100000002cefab471000000021b410ce1000000035591061100000001c14d894100000001c153f8f100000000b3babe0100000005c80b71110000000516e77de100000003af994b610000000275206711000000021b4d9e61000000036afbcb7100000002cefcf05100000001c1690081000000010da7d97100000000b3cb90e100000001ee1c613100000000b3b67ca100000000b3bba2c1000000000000000,0x6040800494808000014000000000100000800000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,31,13],⟨[0,1],[]⟩⟩,[(7684,.height 8),(5733,.vote 1 2),(54325,.vote 2 3),(4900,.vote 4 5),(8559,.vote 6 7),(7098,.vote 7 8),(2245,.both 5 6),(4182,.both 6 7),(5274,.nested 7 8)],0x100000008adc715e100000007d1efc9e10000000774070b11000000068e0e8ed100000006e92a3711000000061ad6c40100000006d42f568100000005e4db75010000000539b158d100000004c028e6e100000004368353d100000003ce23bb4100000003be2f8611000000035e9b39610000000448207a2100000003ce25b9b100000002c7873491000000023071386100000001af521ec1000000026c80f2010000000158b590d10000000158c0f9210000000089e6bc010000000467a1088100000003bd40850100000002dd8154e100000001eb7c294100000001c0e705610000000230717eb1000000016ec65e9100000000d7b06261000000009b84a6c10000000158b5b4010000000089ddb7e10000000089e6d821000000000000000,0x1060000021008000000000004040002004000002000000010000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,31,15],⟨[0,1],[]⟩⟩,[(6944,.height 8),(8193,.vote 1 2),(52945,.vote 2 3),(4308,.vote 4 5),(8438,.vote 6 7),(9025,.vote 7 8),(1947,.both 5 6),(3627,.both 6 7),(4574,.nested 7 8)],0x100000007e6f8b63100000007204d563100000006b9c2749100000005f76432d1000000064a67bf81000000058f75066100000005f2c79891000000055ca43ee100000004c83315410000000456ca1b3100000003e76b9cd10000000384e4633100000003770efb31000000031c28478100000003eaacf8a10000000378e1a81100000002911e7471000000020e165a7100000001961932e100000002322c5c71000000013efb5831000000013f02f3d100000000879ccc01000000033e310ee1000000027c25513100000001aa3f9931000000018551e38100000001e60c4621000000013e16767100000000bb0e5c710000000086df9ae1000000012af64e01000000007792adc1000000007798c3e1000000000000000,0xc00002010420048000000000000004008000110004000000010000000000000020000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,31,23],⟨[0,1],[2]⟩⟩,[(18730,.vote 4 5),(23714,.vote 5 6),(16378,.vote 6 7),(11733,.vote 7 8),(3499,.both 5 6),(6518,.both 6 7),(7836,.nested 7 8),(11592,.late 2 9)],0x10000000e525f4b410000000d06b8f3410000000c5489c0410000000bc26e39310000000cdbf5ca410000000c8ea31fc10000000bb25305210000000b3547f1e1000000091c6a4d510000000865231e61000000059bdeedb100000004c9647a8100000006064e177100000005097c55210000000642e262110000000554f7790100000004329e398100000002d02dc4e10000000284c3a9c1000000043281676100000002193f16010000000219500f5100000000d6eb88010000000555466951000000050974fe61000000031615bb710000000284b9bd21000000021951658100000000d6ec99c10000000284af312100000000d6e089a100000000d6ee1de1000000000000000,0x488000000000000000000000000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated35 : group35.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group36 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,31,23],⟨[0,1,2],[3]⟩⟩,[(24447,.vote 4 5),(24054,.vote 5 6),(16368,.vote 6 7),(9484,.vote 7 8),(3047,.both 5 6),(5678,.both 6 7),(6825,.nested 7 8),(10097,.late 3 9)],0x10000000b58ade6810000000abd799d210000000a3e358e310000000b336a96710000000af010b4410000000a302a8ec100000009c33f6de100000007efa3b2d1000000074ffbb66100000004e2b89931000000042b5dc941000000053f6ff1f1000000046334d2a10000000573f9b6b100000004a4c7636100000003a7f3590100000002734471210000000231984e4100000003a817d28100000001d4157ba100000001d3fd133100000000bb39b00100000004a5201ad1000000046314f66100000002b02609f1000000023187c2a100000001d3e3210100000000bb24ee410000000231a62ba100000000bb3de62100000000bb2a5f61000000000000000,0x120802200000000000000000000000000000000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,11,31,23],⟨[0,1,2,3],[]⟩⟩,[(2185,.height 8),(65301,.vote 1 2),(19123,.vote 2 3),(2485,.vote 4 5),(1024,.vote 5 6),(2981,.vote 6 7),(3599,.vote 7 8),(647,.both 5 6),(1206,.both 6 7),(1450,.nested 7 8)],0x1000000025aae43b1000000021e354bc10000000247494701000000020cab6291000000021b7cb26100000001e23b1aa100000001b2632eb10000000185fd03010000000112e58ef100000000eaca6f81000000012571b7b100000000f580caa1000000012ff57f710000000102cc9e2100000000cc8a96a1000000008afe1661000000007be3eec100000000c9b2be8100000000664ba96100000000663fecb1000000002a0e9a0100000000fcad811100000000eea161e100000000923e9cb1000000007754fca100000000636615a10000000027c6bac100000000774d31a10000000027c787210000000027be2361000000000000000,0x300041183072e07260702084000000040102088000031380000000000000000040000008000000000000,11⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated36 : group36.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group37 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,31,31],⟨[0,1],[]⟩⟩,[(4146,.height 8),(20411,.vote 1 2),(36371,.vote 2 3),(5754,.vote 4 5),(5019,.vote 5 6),(12660,.vote 6 7),(14716,.vote 7 8),(181,.both 5 6),(336,.both 6 7),(404,.nested 7 8)],0x100000005d92c5a4100000005628e244100000005628e244100000004ec515e5100000005cd2bfa7100000005026d63a1000000050040c181000000048b1a4ca100000003fe521231000000039aee5e61000000037622cc110000000305c89621000000031052c61100000002a391302100000002b97244610000000247a4bf7100000001d8acfa610000000220bae60100000001b7524001000000010d7c5ca100000000ec34bc4100000000ec5af04100000000d61e74010000000042748e61000000002135d421000000001bc07ba1000000000b1558010000000021348661000000000b0b2421000000000b1e3e21000000000000000,0xc008440000000200621048640101108000100624810209000000422100000001849000000000002000800000440000000000000000000000018020000000000080000004000000000000000000000000018004090000000401988c6484b10710009dca40400000402420000010000614000000000180000000000000000000000000000000000c000000000000000000000000000000000000000000000002,10⟩,
  ⟨⟨[0,0,1,1,7,7,11,31,39],⟨[0,1],[2]⟩⟩,[(43624,.vote 4 5),(25170,.vote 5 6),(13070,.vote 6 7),(6045,.late 2 7),(6045,.late 2 8),(6045,.late 2 9)],0x10000001397842b010000001190ab76010000001079e92c610000000f89d2c10100000010e12b80f10000001036c5a8010000000f20035e610000000e2fecf3010000000b7c2157010000000a223b8901000000093ba25501000000076e6fed01000000088eaf6e0100000006c17d0601000000076e6fed0100000006148a1f010000000480fe04010000000480fe04010000000360be830100000005679738010000000360be83010000000206d8b5010000000159e5ce0100000006148a1f0100000004baa451010000000567973801000000040db16a010000000206d8b5010000000159e5ce010000000159e5ce01000000000000000,0x200000800008000000000000001000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,31,39],⟨[0,1,2],[3]⟩⟩,[(42759,.vote 4 5),(22239,.vote 5 6),(13608,.vote 6 7),(300,.nested 4 5),(150,.successor 5),(5105,.both 6 7),(10210,.late 3 8),(5630,.late 3 9)],0x10000000f540f98410000000e609444410000000d954feb410000000f2ac472f10000000ea6093f310000000d9d1591910000000cdc8d656100000009fe10c541000000092fd5e5c10000000845b22e9100000006bca57b51000000078fe50511000000061fe3229100000006afc199d10000000583100fd100000004153ee77100000004153c3fc1000000030fef938100000004e64db711000000030fef938100000001d65a28010000000139917001000000056d9c7da1000000044981cf7100000004bb61cb4100000003acbddee100000001d65bbfd10000000139949fa10000000139949fa1000000000000000,0x1800090400000020000000000000008000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated37 : group37.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group38 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,31,39],⟨[0,1,2,3],[]⟩⟩,[(850,.height 6),(850,.height 7),(1070,.height 8),(66363,.vote 1 2),(11517,.vote 2 3),(6365,.vote 4 5),(5724,.vote 5 6),(4047,.vote 6 7),(3214,.vote 7 8)],0x1000000032517840100000002d5d76e010000000374579a0100000002d5d76e0100000002d5d76e010000000286975801000000023757420100000001e8172c0100000001cfc5960100000001808580010000000198d716010000000149970001000000013790be010000000100a23e0100000000c9b3be0100000000e205540100000000ab16d40100000000d56eac010000000089544001000000005bd6be01000000003d39d40100000000dade460100000000aa3b1a0100000000c28cb0010000000091e984010000000048f4c2010000000030a32c010000000030a32c01000000000000000,0x48ecf0f73e8fbcfd8fde7e8fef3e3c0000002010208003633ec73cfd8f3cfd8fbcfd1fb31c18e781807003873af1f3e79f18701e1cc4000000000000,16⟩,
  ⟨⟨[0,0,1,1,7,7,11,31,47],⟨[0,1],[2]⟩⟩,[(41882,.vote 4 5),(22826,.vote 5 6),(12918,.vote 6 7),(314,.nested 4 5),(157,.successor 5),(5338,.both 6 7),(10677,.late 2 8),(5888,.late 2 9)],0x100000012bdaa8aa100000010e3bcdba10000000fe51c9cc10000000f108c07210000000fdc75ae110000000f51a6b6610000000e3c9341410000000d733c46c10000000b4f36f421000000099b73fd8100000008e117cc51000000070ba6ddf10000000826a413b10000000667a781f100000006fe31dda100000005c3b9b7210000000445218561000000044525e1010000000333d9c4d1000000051fa0b8a10000000333c7755100000001ebe54b010000000147ee3201000000047bc9386100000003d7cb02c100000001ebef21210000000147f338410000000147e49241000000000000000,0xc00002000008000000000000000800000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,31,47],⟨[0,1,2],[3]⟩⟩,[(37483,.vote 4 5),(24505,.vote 5 6),(16032,.vote 6 7),(2122,.vote 7 8),(279,.nested 4 5),(139,.successor 5),(4738,.both 6 7),(9477,.late 3 8),(5226,.late 3 9)],0x10000000fb3d5e8610000000ed1d4bdc10000000e1526d9a10000000eca27e9e10000000e4ef34ba10000000d5904e9c10000000ca64da1410000000abfe50321000000093d1e93810000000897d44e1100000006f722ab7100000007f244ba7100000006658405b10000000634e5c2e1000000051dc4da2100000003faae5e410000000443bfd8c10000000332c8f111000000048c28092100000002d7a5a49100000001b49041010000000123149a0100000003fad4c4e1000000036939d5c100000001b4abab2100000001231829410000000123098341000000000000000,0x80000080000000000000000080000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,31,47],⟨[0,1,2,3],[]⟩⟩,[(1084,.height 6),(1084,.height 7),(1084,.height 8),(63516,.vote 1 2),(25459,.vote 2 3),(1720,.vote 4 5),(668,.vote 5 6),(3342,.vote 6 7),(2041,.vote 7 8)],0x100000002c49e4001000000026793e40100000002a59acc010000000248907001000000026793e401000000020a89880100000002298cfc0100000001cc82a001000000020f3ab40100000001b230580100000001d133cc010000000174297001000000015525fc0100000001171f140100000000d9182c0100000000f81ba00100000000ba14b80100000000e1de4401000000009b114401000000005d0a5c01000000003e06e80100000000d9182c0100000000ba14b801000000005d0a5c01000000003e06e801000000003e06e801000000000000000,0x220000c04820010002904000002,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,31,55],⟨[0,1],[2]⟩⟩,[(31639,.vote 4 5),(25216,.vote 5 6),(17812,.vote 6 7),(7206,.vote 7 8),(8,.successor 5),(3126,.both 6 7),(5823,.both 7 8),(9171,.late 2 9)],0x10000000be6c254610000000ae05feb610000000a53677f4100000009da381a610000000a7a2e86a10000000a2ddedfa10000000993c0cfc10000000921243cc100000007ccfe18610000000706c497010000000615de9481000000051649956100000005bfc4166100000004c6c1e92100000003f2e80e4100000003462fbf4100000002abd3c45100000002fcd44fa1000000026f2c36e1000000030be1619100000001fd87c921000000012bd5be3100000000d79b2c6100000002cd24fb11000000023ff0640100000000bff5de2100000000c004a7c1000000000000000,0x400010000000000000000000000000000000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated38 : group38.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group39 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,31,55],⟨[0,1,2],[3]⟩⟩,[(3008,.vote 1 2),(10426,.vote 2 3),(21803,.vote 4 5),(24688,.vote 5 6),(16852,.vote 6 7),(8116,.vote 7 8),(2605,.both 6 7),(4853,.both 7 8),(7649,.late 3 9)],0x1000000091349e6e1000000089db6a381000000083872f3e1000000093ee75a81000000087e29221100000007fda12b91000000079dd7d5810000000682c50de100000005dd353c61000000051536b861000000043fda1ef100000004cd1727e100000003fd34e801000000034b1c5db100000002bacd01b1000000023a2c8351000000027f3785d10000000208cb8b81000000028a39c2e100000001a9846d9100000000fa30101100000000b46610210000000255b1ef7100000001e002b7a1000000009fff6b4100000000a003e121000000000000000,0x8000a10000800000000000000000000100000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,31,55],⟨[0,1,2,3],[]⟩⟩,[(663,.height 6),(663,.height 7),(854,.height 8),(68509,.vote 1 2),(19630,.vote 2 3),(1787,.vote 4 5),(1783,.vote 5 6),(3069,.vote 6 7),(3043,.vote 7 8)],0x1000000025e059a01000000021fa6ce01000000024b0da501000000020caed901000000021fa6ce0100000001e148020100000001add71001000000018126a201000000016e2ead01000000012fcfe1010000000142c7d6010000000104690a0100000000f6e8020100000000cb812b0100000000a01a540100000000b31249010000000087ab720100000000a8246f01000000006c81198100000000494ca6010000000030ddc4010000000097bfa8010000000071cfbe010000000025efea010000000025efea01000000000000000,0x1430c64e1c679078cf00f19e03c4cf814400000008001100040200060c38e7c7380000001c660000000000000000000000000,14⟩,
  ⟨⟨[0,0,1,1,7,7,11,31,63],⟨[0,1],[2]⟩⟩,[(9542,.vote 1 2),(16567,.vote 2 3),(24383,.vote 4 5),(17384,.vote 5 6),(14427,.vote 6 7),(4541,.vote 7 8),(3230,.both 6 7),(6459,.late 2 8),(3467,.late 2 9)],0x10000000c5c910d810000000b4094db810000000aa80177410000000a2498a9810000000c011eeaa10000000a61b9eae100000009bb90e9e1000000093ef2ea8100000007eca0458100000006f964e9c10000000666a53cc1000000055173d92100000005b4a7e18100000004a6414c41000000042ea9e161000000036f16e96100000002b64ebfc1000000030be5d86100000002531daec10000000319975ce100000001effcbf71000000012993330100000000c662220100000002531ae64100000000c6596ac100000000c66810c1000000000000000,0x20000000010000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,31,63],⟨[0,1,2],[3]⟩⟩,[(12303,.vote 1 2),(21588,.vote 2 3),(19665,.vote 4 5),(13224,.vote 5 6),(12404,.vote 6 7),(4016,.vote 7 8),(198,.successor 5),(2897,.both 6 7),(5397,.both 7 8),(8308,.late 3 9)],0x100000009a63d7fc1000000092689084100000008be3615c10000000a515ef74100000009226f6f5100000008968be2310000000834507a8100000006d77e79c1000000064169c8e1000000054c5776e1000000046a6797b100000004f0c6ddc1000000042ba145810000000392e0a7f100000002fdbb80f1000000026eb2ded1000000028e29ae110000000215cece0100000002c7befc2100000001bcdc7131000000010addf71100000000b1eff2210000000215d16f2100000000b1eee9c100000000b1f39ba1000000000000000,0x400001000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,31,63],⟨[0,1,2,3],[]⟩⟩,[(937,.height 6),(937,.height 7),(937,.height 8),(66187,.vote 1 2),(20604,.vote 2 3),(2260,.vote 4 5),(2625,.vote 5 6),(3580,.vote 6 7),(1932,.vote 7 8)],0x1000000031444e00100000002c3d87f0100000002f976150100000002a909b40100000002c3d87f0100000002736c1e010000000224b4c00100000001e28a460100000001c7bb7b0100000001774f1a0100000001921de5010000000141b184010000000126e2b90100000000f145230100000000bba78d0100000000d676580100000000a0d8c20100000000d6765801000000008609f70100000000506c610100000000359d960100000000a0d8c20100000000359d960100000000359d9601000000000000000,0x10004200200000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,31,75],⟨[0,1],[]⟩⟩,[(3753,.height 7),(8683,.height 8),(48156,.vote 2 3),(18409,.vote 4 5),(17503,.vote 5 6),(3496,.both 5 6)],0x10000000cf02620810000000b8c5a24810000000b51054b8100000009f5ccfac10000000b523ef64100000009f979fb0100000009eac5fa010000000895adff0100000007599c3001000000061c0df94100000005ac98e98100000004b42c660100000004f1332c0100000003f8c6a88100000007b2aae60100000006f735f901000000056d825d810000000409b7590100000003797df601000000043e2e0801000000022feda40100000003797d27c100000001f0d86201000000042307fe01000000035afcbb810000000218de28c100000001421f610100000000d6bf960100000000d6bef101000000000000000,0xe2630c40018d6d286001000000001800000000000000000000000000000000,7⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated39 : group39.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group40 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,31,79],⟨[0,1],[]⟩⟩,[(3499,.height 7),(8976,.height 8),(34055,.vote 4 5),(44603,.vote 5 6),(5608,.vote 6 7),(3259,.both 5 6)],0x10000000dbd07f4c10000000c581e53c10000000c581e53c10000000afa0f1db10000000cd432d5f10000000b7990d5610000000b6bdbff810000000a14a7346100000008228705d1000000072f6a46a100000005af1a5ef100000004ae48c9e1000000054afeedf1000000044a2d58e1000000086e1abfa100000006b2cde891000000055b0506d100000003f6259501000000037c4812810000000472aa2fa10000000255a423e1000000037c3f95d100000002019c60010000000320ca8eb100000001f480b851000000012c52530100000000c836e20100000000c83017e1000000000000000,0x78d3548e000e35b4d23800040000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,11,31,95],⟨[0,1],[]⟩⟩,[(16,.height 7),(7053,.height 8),(38209,.vote 1 2),(21692,.vote 4 5),(30899,.vote 5 6),(2116,.vote 7 8),(15,.both 5 6)],0x1000000089bd43fc100000007d19558c100000007d19558c100000007075e84f1000000089c728fe10000000707f4c1e10000000707e49b81000000063db5dae10000000572d0909100000004a917c02100000004a83af64100000003de85a77100000003de429c31000000031479a56100000003e2ad2ad10000000318087a01000000024d53a2d10000000315453901000000024b06520100000003f0454c21000000025c91916100000001956b2ec10000000193936e0100000000024bd0710000000000ea60010000000000ebe061000000000000000,0xc0c0031070000000000000000000000000000000000000000810002230000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,11,31,111],⟨[0,1],[]⟩⟩,[(1936,.height 7),(4818,.height 8),(37242,.vote 1 2),(26033,.vote 2 3),(11215,.vote 4 5),(18756,.vote 5 6)],0x10000000794efe20100000006d3b41c010000000677634c0100000005b627860100000007389f120100000005b627860100000005b627860100000004f4ebc001000000049000ca0100000003c589bc0100000003ab1a280100000002e9de62010000000360d47c01000000029f98b60100000004a2775a0100000003e13b9401000000029f98b6010000000228a29c0100000001e3156f0100000002b1386e01000000019d884201000000019d8842010000000113b02c0100000000a62b1001000000006ec76001000000000000000,0x306230002091800400000000000200000000000000060c462002543000020000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,11,31,127],⟨[0,1],[]⟩⟩,[(80,.height 7),(5521,.height 8),(31453,.vote 1 2),(48999,.vote 2 3),(3730,.vote 4 5),(6409,.vote 5 6),(3808,.vote 7 8)],0x100000006db135101000000063ad45e01000000060f23d7510000000572958cc100000006a58bb40100000005650dce0100000005650dce0100000004c4cedb01000000045a17850100000003b976ea0100000003fece12e10000000362f3f10100000003573c6e0100000002b6fd7b01000000045adad50100000003ba9be20100000002b6fd7b0100000002d44842810000000234094f810000000315c90f0100000001d9df090100000001d9df0901000000013bea0601000000000493e001000000000000000,0x110e8080400600280000000000000000000000000000420311088003000c00442062000800000000000800000000000000000000000000000000002,8⟩,
  ⟨⟨[0,0,1,1,7,7,11,31,159],⟨[0,1],[]⟩⟩,[(9983,.height 8),(25400,.vote 4 5),(27366,.vote 5 6),(21531,.vote 6 7),(1642,.successor 4),(3959,.both 5 6),(7376,.both 6 7),(2743,.successor 7)],0x10000000a4bf5d5c1000000092e5828c1000000092e5828c100000008480819710000000b53d124d10000000a59f46ce10000000a2a487b81000000095bce64e1000000059e31841100000006824bde2100000004e5add5b1000000042230586100000003b04466b100000003a8b8b3610000000599f9ab7100000005156c7721000000039cb0c711000000023bdd7b0100000001c25532010000000595d012210000000335d66d310000000335d3efb1000000019e46b00100000002d992f82100000000f331a76100000000f32fa961000000000000000,0x42000000000000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated40 : group40.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group41 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,31,191],⟨[0,1],[]⟩⟩,[(8904,.height 8),(36009,.vote 2 3),(8681,.vote 4 5),(18150,.vote 5 6),(16381,.vote 6 7),(1486,.nested 2 3),(10,.successor 3),(1857,.successor 4),(5190,.both 6 7),(3333,.successor 7)],0x100000009ab0d7a0100000008b738d281000000084cef598100000007ad8c20810000000b9c72c2510000000a93c9b0610000000a13ac59a1000000095541c181000000059a41628100000006d84089c100000005cf5ba5c100000004fa9183a1000000045b7af081000000045b388241000000045bc149e100000003bc56bde1000000027d9567b1000000027d904be100000001de307ac100000004fb2acf61000000031cf8a0b100000001de29ab01000000013ec67201000000013ecd41c1000000000000000,0x604001000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,31,223],⟨[0,1],[]⟩⟩,[(9858,.height 8),(36228,.vote 4 5),(30439,.vote 5 6),(11983,.vote 6 7),(2056,.successor 3),(5746,.both 5 6),(3690,.successor 6)],0x10000000bce981c810000000aef608e810000000aef608e8100000009a6990f210000000a6db375510000000a3ef752410000000953a8190100000008f62d664100000006e4b515e100000006344493c100000004d348e4a10000000422d389410000000422d11ca100000003725bc141000000082d83db2100000006e4bc5bc100000004987b25e100000002c1df2001000000021167580100000005be9f63c1000000028711614100000003725cf7910000000160ef90010000000160f46941000000000000000,0x41000c106004000000000000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,11,31,255],⟨[0,1],[]⟩⟩,[(10052,.height 8),(37056,.vote 4 5),(41170,.vote 5 6),(11722,.vote 6 7)],0x10000000d7b1490010000000c5b7d84010000000c5b7d84010000000b3be678010000000c5b7d84010000000b3be678010000000b3be678010000000a1c4f6c0100000008fcb8600100000007dd21540100000007dd21540100000006bd8a480100000006bd8a4801000000059df33c0100000007dd21540100000006bd8a4801000000047e5c3001000000047e5c3001000000035ec52401000000059df33c01000000035ec52401000000035ec52401000000023f2e1801000000000000000,0x8000000000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,39],⟨[0,1],[]⟩⟩,[(43,.height 6),(7669,.height 7),(45008,.vote 1 2),(6714,.vote 3 4),(39173,.vote 4 5),(1359,.vote 6 7),(34,.nested 4 5)],0x1000000081a627b01000000073dbe1b01000000073dbe1b01000000067ea05301000000075a89ee8100000005a1412e8100000005a1412e8100000004c4db1001000000030c50be01000000030b15cd01000000023a215e81000000023679b34100000002319e6a0100000002306379010000000522c4cf81000000044799a20100000002904a410100000001bbaffc0100000001b6d2de010000000009c5388100000000061d8d410000000003b0d301000000000275e20100000000026e8f01000000000000000,0x3c0769ee9a43810780000000001c0d3b4d1800000000000f03b4f769da691e001000003026cfffffff5100000000000c0d3b5460000000000002,36⟩,
  ⟨⟨[0,0,1,1,7,7,11,47],⟨[0,1],[2]⟩⟩,[(65995,.vote 4 5),(10332,.vote 6 7),(92,.nested 4 5),(115,.late 2 7),(23466,.late 2 8)],0x100000017a5ef2101000000150346ba010000001350ecd0210000001261b716010000001350660c2100000012602e050100000010f70651210000000fbf7efd010000000d797603010000000ac902d9010000000b0871dc8100000008627f2c810000000af4b4268100000008520bbf810000000fb79981010000000d18e3d80100000007d8d6b201000000054be56001000000053ebc3c010000000010736d0100000000069492010000000006949201000000000000000,0x0,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,47],⟨[0,1,2],[3]⟩⟩,[(66040,.vote 4 5),(10258,.vote 6 7),(81,.nested 4 5),(101,.late 3 7),(23520,.late 3 8)],0x1000000150e9bba41000000135b71a4e1000000126bc4f041000000135afbb961000000126a6c170100000011007dc9410000000fc85abfe10000000d7d39e1010000000acc176c010000000b06ea040100000008603711410000000af5888d810000000851bb2e810000000fc16b8ac10000000d21163b8100000007de1a5a01000000054d698f010000000541d34001000000000e774ee10000000005c77e010000000005cb2781000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,11,47],⟨[0,1,2,3],[]⟩⟩,[(561,.height 6),(2512,.height 7),(62672,.vote 1 2),(11980,.vote 2 3),(7982,.vote 3 4),(12112,.vote 4 5),(1733,.vote 5 6),(448,.nested 4 5)],0x100000002c9062e01000000027ab7cb0100000002c9062e0100000002192f880100000002192f880100000001c4788501000000015fbbf201000000010e393f01000000018800c88100000001200fe5810000000127dbbf0100000000cff06c010000000198c8700100000001541e500100000000bdf8d00100000000cfd32001000000008fbce00100000000502e1f81000000002019c60100000000200b2001000000000000000,0x38f1f1f19348c3c78f174e078f0ed703c0ed700180000000,11⟩,
  ⟨⟨[0,0,1,1,7,7,11,55],⟨[0,1],[2]⟩⟩,[(8287,.vote 3 4),(65070,.vote 4 5),(104,.wait 3 4 3),(1545,.both 6 7),(18827,.late 2 8),(6167,.slope 6 7)],0x10000000fd9786da10000000dbf1acfa10000000cb19428c10000000c60695e010000000ba45244f10000000afb452fd100000009d360661100000008e05a1e81000000058a6f51a100000004aa83fbe10000000832c061b100000004a4908be1000000036fc8cdf1000000028fdeeae1000000076e56b65100000006334fbd5100000003bd41cb5100000003b74e5b51000000028280d2a1000000029faf2e5100000001bfc830a1000000000000000,0x702692000000181300000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated41 : group41.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group42 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,55],⟨[0,1,2],[3]⟩⟩,[(8809,.vote 3 4),(68166,.vote 4 5),(139,.wait 3 4 3),(2064,.both 6 7),(17378,.late 3 8),(3444,.slope 6 7)],0x10000000dc2b4a1410000000cc69c02510000000c731438410000000ba9903c110000000b10c4020100000009fcf65541000000091f36b00100000005de153221000000053c1c0c0100000008b0b040e1000000053427ea0100000003ece27981000000034aebc60100000007ee07c601000000069e675d0100000003ff268b0100000003f732690100000002afe32e0100000001e5cba0410000000143d9d201000000000000000,0x3819a4600000010380000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,55],⟨[0,1,2,3],[]⟩⟩,[(90,.height 6),(1426,.height 7),(55119,.vote 1 2),(20747,.vote 2 3),(12080,.vote 3 4),(9770,.vote 4 5),(539,.vote 5 6),(229,.vote 6 7)],0x10000000173ca390100000001486ab5010000000173ca3901000000011d0b3101000000011d0b310100000000f1abad01000000009d7fd301000000009aeca50100000000f1abad01000000009aeca5010000000072204f01000000006f8d210100000000f4ca040100000000cbfdae01000000007a650201000000007a650201000000005198ac010000000007b98a010000000005265c01000000000000000,0x1c78f109a40703c7869c0f10ed701c0d380030000411d0000300c0c0c02,11⟩,
  ⟨⟨[0,0,1,1,7,7,11,63],⟨[0,1],[2]⟩⟩,[(73220,.vote 4 5),(7239,.vote 6 7),(47,.late 2 7),(19495,.late 2 8)],0x100000013a2fabd010000001173e0db01000000100bc5f4410000000f4539b801000000100b3c42410000000f44543a010000000e189d6e410000000d15e676810000000b03dbca0100000008d04019010000000b03dbca0100000008d040190100000008db849e8100000006ac6abc810000000d1289de010000000ae4c83901000000068944ef01000000068944ef01000000045b834a010000000002b07a01000000000000000,0x2000000000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,63],⟨[0,1,2],[3]⟩⟩,[(72932,.vote 4 5),(7574,.vote 6 7),(32,.both 6 7),(19461,.late 3 8)],0x100000011631788010000000ffc593a210000000f36974b010000000ffc025e210000000f3617c1010000000e0b4eed210000000d09bbb5010000000b0516310100000008d1ea4f010000000b0516310100000008d1ea4f0100000008e1fc4d8100000006b55622810000000d0746b4010000000adb6875010000000683abf7010000000683abf7010000000457def2010000000001f73401000000000000000,0x82000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,63],⟨[0,1,2,3],[]⟩⟩,[(59,.height 6),(1408,.height 7),(58218,.vote 1 2),(20696,.vote 2 3),(10625,.vote 3 4),(8340,.vote 4 5),(261,.vote 5 6),(393,.vote 6 7)],0x10000000174e08b01000000014ae7ea010000000174e08b010000000120ef49010000000120ef490100000000f6f6a80100000000ccfe070100000000a305660100000000f6c3630100000000a305660100000000a305660100000000790cc50100000000f1b3000100000000c96a80010000000078d980010000000078d9800100000000509100010000000003604201000000000000000,0x8e38e31c12038e38e31e01c718b40f03b5c00180000188c001840000006,10⟩,
  ⟨⟨[0,0,1,1,7,7,11,75],⟨[0,1],[]⟩⟩,[(21861,.height 7),(19842,.vote 4 5),(14574,.vote 5 6),(6316,.successor 3),(8421,.nested 4 5),(17651,.both 5 6),(11335,.successor 6)],0x100000014f9d80281000000133d190781000000133d19078100000010784be4b100000011aea178f10000001210019e210000000f3d2d73410000000f4b31ede100000009694c1e51000000083c2d0ca100000009693c06f100000007d7b84af100000004b49d757100000003877948e10000000e03b14cf10000000bc3b93a1100000005e1da531100000005e1c635e1000000025a4d740100000008a6b9f011000000070f138741000000025a6134e1000000025a511d81000000000000000,0x53124000,5⟩,
  ⟨⟨[0,0,1,1,7,7,11,79],⟨[0,1],[]⟩⟩,[(21738,.height 7),(20072,.vote 4 5),(14715,.vote 5 6),(6280,.successor 3),(8374,.nested 4 5),(17551,.both 5 6),(11271,.successor 6)],0x100000014db9936410000001321577041000000132157704100000010608af5f100000011953f3e1100000011f60cb8610000000f274db8010000000f3538ede1000000095bbc129100000008305b6a21000000095bc36b3100000007cc8808f100000004ade1b4310000000382726b610000000e73778e010000000bb2ab13b100000005d950f5f100000005d95a24c10000000256ed32010000000704ceddc10000000256ed2c610000000256f48501000000000000000,0xa6248000,5⟩,
  ⟨⟨[0,0,1,1,7,7,11,95],⟨[0,1],[]⟩⟩,[(18257,.height 7),(37260,.vote 4 5),(23200,.vote 5 6),(3808,.successor 3),(10641,.both 5 6),(6833,.successor 6)],0x100000013504a304100000011b2e68d4100000011b2e68d410000000f51fe091100000010c27d3861000000106be7b8210000000eb82a34810000000e0b05b2210000000a36ab857100000008efc02ae100000006622eb7c1000000051b4f4481000000051b5901d100000003d47aa3a10000000c97870d410000000a369e8911000000066227248100000003d487a001000000028dafc001000000028da2c3a1000000000000000,0x240000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,11,111],⟨[0,1],[]⟩⟩,[(22152,.height 7),(21898,.vote 4 5),(29688,.vote 5 6),(2680,.successor 3),(11281,.nested 4 5),(7491,.both 5 6),(4810,.successor 6)],0x1000000159a095061000000136cf02061000000136cf020610000001106ede29100000012f24553f100000011ab39532100000010787d14410000000f4532c5e10000000ab9265e3100000008f762a2a10000000eb8b6d9610000000bd58a6cf100000007c090be7100000005d073c6e10000000dcafd38110000000b64f3a74100000005171d7ce100000008c8ff1a6100000003e05134010000000326e14781000000000000000,0x410000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated42 : group42.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group43 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,127],⟨[0,1],[]⟩⟩,[(19450,.height 7),(33977,.vote 4 5),(46573,.vote 5 6)],0x100000015bcb08c010000001390387e010000001390387e010000001163c070010000001390387e010000001163c070010000001163c070010000000f374862010000000d0ad054010000000ade5846010000000ade58460100000008b1e0380100000008b1e038010000000685682a010000000d0ad054010000000ade5846010000000685682a010000000685682a010000000458f01c01000000000000000,0x0,4⟩,
  ⟨⟨[0,0,1,1,7,7,13,2],⟨[0,1],[]⟩⟩,[(6703,.height 7),(31762,.vote 1 2),(10486,.vote 4 5),(12733,.vote 5 6),(33946,.vote 6 7),(131,.successor 3),(678,.nested 4 5),(1422,.both 5 6),(2139,.both 6 7)],0x1000000077bcd8d4100000006bb474c5100000006b248527100000005fb190f410000000784f8f8a1000000060ceb70a10000000612e67361000000055bb923e1000000045b60bda100000003bc04b9a10000000395e1e68100000002de4a836100000002ec26f901000000024ccedc61000000029fb837510000000200cbe421000000016f415761000000016f238be1000000010e2671e100000001adfa1af100000001748712f1000000013b6c0ed1000000014d3e703100000001231f5c6100000000a9da2f11000000009191640100000000a1b0a941000000007940a7010000000048c6dc51000000003081f8a1000000009199728100000000308d72c100000000307e8d01000000000000000,0x1c4508018804003000000004000001740080002008008000004000000002f44a1810e0009801800380000000e00000000000000038000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,13,3],⟨[0,1],[]⟩⟩,[(6664,.height 7),(31225,.vote 1 2),(10669,.vote 4 5),(12989,.vote 5 6),(34100,.vote 6 7),(130,.successor 3),(676,.nested 4 5),(1416,.both 5 6),(2130,.both 6 7)],0x1000000076747cd4100000006b0d1ffe100000006a7dcb6a100000005f1c6aec100000007798c7dc10000000603ab99c10000000609a026c10000000553857fc100000004546fc68100000003b62559410000000390ad8d4100000002da2ceac100000002e772cc4100000002491f20c1000000029beebc2100000001fdfe5841000000016cfe1741000000016d192941000000010c654d410000000172d77da10000000139fed321000000014be3be210000000121f04ac100000000a90d38210000000090f5718100000000a11712810000000078da11510000000048758b2100000000305486410000000090f2b80100000000304c6501000000003059ee01000000000000000,0xe228400c402001800000002000000ba0040001004006000004000000bd128604380026006000e000000038000000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,13,5],⟨[0,1],[]⟩⟩,[(10698,.height 7),(38185,.vote 1 2),(9978,.vote 4 5),(9211,.vote 5 6),(16303,.vote 6 7),(208,.successor 3),(2699,.nested 4 5),(5658,.both 5 6),(7059,.nested 6 7)],0x10000000aa265da41000000097646cc4100000009db41a0c1000000088ff22be10000000aee103a810000000895d21e81000000091298b14100000007c74a3d41000000057c83b4a100000004b3ddc7c100000004f4298a8100000003eb2c1111000000032a2167e100000002617d7cc10000000494c9232100000003d85e764100000001f5abaad100000001f59749a100000000d039aa0100000005ca214ec100000004e6eeaee10000000569953441000000048663954100000002a3b9e1a1000000024330c9c100000002837c8c8100000001e29be8110000000121913ee100000000c10a28c100000002c5f1a5a10000000243451b0100000000c11c784100000000c10c2a81000000000000000,0x481210000000000012400400000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated43 : group43.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group44 : List Query := [
  ⟨⟨[0,0,1,1,7,7,13,7],⟨[0,1],[]⟩⟩,[(1512,.height 5),(5694,.height 7),(31086,.vote 1 2),(2250,.vote 3 4),(18352,.vote 4 5),(13532,.vote 5 6),(26062,.vote 6 7),(30,.successor 3),(672,.nested 4 5),(810,.both 6 7)],0x1000000082cc9e4e1000000075f7b4ce100000007600ca64100000006b5e4aeb100000007eb8129810000000650e3f98100000006544c11c1000000058bcbf1c1000000048643b90100000003e0c1a14100000003b37db0c100000002f5fa10c1000000030b4348c10000000265c800c100000002bbadb021000000020b328041000000017b007041000000017b007041000000011adf104100000001b081c0c100000001204fb0c100000000a8370021000000009024708100000000c03f58210000000078213451000000004815a021000000003009e0410000000090321001000000003010b001000000003010b001000000000000000,0x1e071e80500c0000008000079c838b80b01801800180000079c878bc00b00e00038000007b90881010100100003ce421030180c00600002,9⟩,
  ⟨⟨[0,0,1,1,7,7,13,9],⟨[0,1],[]⟩⟩,[(8038,.height 7),(27767,.vote 1 2),(38385,.vote 2 3),(2990,.vote 4 5),(16447,.vote 6 7),(1128,.nested 4 5),(2364,.both 5 6),(2880,.nested 6 7)],0x100000007e6f74ac10000000700ff38c100000005a27fe701000000058957a10100000007964c994100000005a129954100000004d619e1c100000004b89abac100000004420cf8010000000390f40e0100000004421994c10000000390fedd810000000327b78ac1000000029ef3f98100000002d705a441000000029f7267c100000001c87a070100000001c8813c01000000012724a40100000002b654e12100000001e856812100000001e07d9101000000019359f8a100000000c9aabbc100000000c9af3ce10000000050aab18100000001289c184100000000f203af010000000050aab1810000000050ae4c01000000000000000,0x4190187628310040000006000c010001834131620cb00808040000,7⟩,
  ⟨⟨[0,0,1,1,7,7,13,11],⟨[0,1],[2]⟩⟩,[(42175,.vote 1 2),(9990,.vote 4 5),(7845,.vote 5 6),(8252,.vote 6 7),(3150,.nested 4 5),(6603,.both 5 6),(9367,.both 6 7),(12617,.late 2 8)],0x10000000b1c9ec10100000009b3a5160100000008f1b473a1000000086f15d5710000000c141bb0410000000a0418fca1000000095ded8a2100000008cd6c540100000005544daa91000000054814d2810000000516d043310000000466b033c1000000031ad3b8b100000002a40b8a0100000004868ef1a10000000466b701210000000233646c91000000023355667100000000e15c7f61000000060df8bf710000000547fa568100000002a3ff5461000000023348f55100000000e1528b4100000002a402b4c100000000e15a3de100000000e14e3901000000000000000,0x904400000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,13,11],⟨[0,1,2],[]⟩⟩,[(5622,.height 7),(30657,.vote 1 2),(42997,.vote 2 3),(484,.vote 4 5),(19144,.vote 6 7),(181,.nested 4 5),(379,.both 5 6),(537,.both 6 7)],0x10000000493738ce100000003e3759b810000000351c208e1000000049186d221000000034fd54e21000000034489f5c100000002b1e005c1000000031785dbc1000000027e1cf36100000003179a0871000000027e2e3e4100000002ea4a4d310000000257579dc100000001fefe39410000000165e33941000000013f125c61000000013f1de3a100000001253978a1000000004bf4434100000000409bb73100000000204565f100000000204c9a81000000000ce4ac810000000026cb1941000000000cec71e1000000000cf23581000000000000000,0x140c71d782615c2e0cfa8615c1b89826cf2fcff703f74cb0581da0fd0048000006fc0698570570ee13061df798ae0ce5826ce5380fdece003ea40c13002c0002,17⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated44 : group44.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group45 : List Query := [
  ⟨⟨[0,0,1,1,7,7,13,13],⟨[0,1],[]⟩⟩,[(7336,.height 7),(30101,.vote 1 2),(19238,.vote 4 5),(16513,.vote 5 6),(24998,.vote 6 7),(321,.nested 4 5),(673,.both 5 6),(820,.nested 6 7)],0x10000000897801c0100000007c59da40100000007c59da40100000006f7713c9100000008c7e05a4100000007241b6a410000000732aaefe1000000065d36c5a1000000054c402b7100000004a3762ee1000000040860b01100000003458c562100000003b804c9d10000000300ab47a100000001efce1f3100000001e7af1de100000001a2cae74100000001a2c497010000000174d9380100000000a4d973e10000000089d1e5a10000000044ea86e100000000396a28e10000000016f8d7a100000000547281310000000044e75ec10000000016f8d7a10000000016f5af81000000000000000,0x3042252520c0020000010000c90180840080100020001a4462d2220c20040020000c900000000000000324060200000100020002,10⟩,
  ⟨⟨[0,0,1,1,7,7,13,15],⟨[0,1],[2]⟩⟩,[(32262,.vote 1 2),(9953,.vote 4 5),(7110,.vote 5 6),(7480,.vote 6 7),(8392,.both 1 2),(3455,.nested 4 5),(7241,.both 5 6),(10272,.both 6 7),(13836,.late 2 8)],0x10000000970c6380100000008e6aad6810000000bd260be01000000093fa7a5110000000b9d4e98410000000913b19ec10000000c490f12e100000009a71beda100000005d8132df100000005caac75e10000000594c0758100000004d39996e100000003679da75100000002e55beea100000006f9f3252100000004d38b7b310000000269c7f4c10000000269d1c7a100000000f7227c0100000005ca91fda100000002e54501e10000000269c360e100000000f716f6a100000002e54d19c100000000f71714a100000000f71ef081000000000000000,0x242000000005204000,5⟩,
  ⟨⟨[0,0,1,1,7,7,13,15],⟨[0,1,2],[]⟩⟩,[(6470,.height 7),(36617,.vote 1 2),(17345,.vote 4 5),(15452,.vote 5 6),(23396,.vote 6 7),(119,.nested 4 5),(248,.both 5 6),(352,.both 6 7)],0x10000000710be35410000000710be3541000000065901ea0100000007d8f445410000000666bce141000000066942e04100000005b101138100000004e40bb881000000043809e701000000039562d34100000002e11e8c810000000377987b8100000002c795af01000000023ddf19410000000189da040100000001706772010000000170940901000000015f8e20010000000032c8938100000000195f870100000000153b7c610000000008796f0100000000195c468100000000086ca901000000000882f481000000000000000,0x130114808004880000008001f7f321838ba4441a280f7f65a0009a40007f7ffbb4700780910088044001002,32⟩,
  ⟨⟨[0,0,1,1,7,7,13,23],⟨[0,1],[2]⟩⟩,[(31798,.vote 1 2),(2126,.vote 3 4),(19439,.vote 4 5),(17063,.vote 5 6),(14099,.vote 6 7),(243,.successor 3),(2230,.both 5 6),(4381,.both 6 7),(8621,.late 2 8)],0x100000009d33cbbd100000008e38a6dd1000000084d9290c10000000810c68a0100000008e69e6f51000000078bbdf731000000072307a03100000006aea30981000000057114fa2100000004aa0face100000003ae886b0100000002f0bae171000000035a136d4100000002930f772100000002fb7cfc3100000002cb95e7f100000001f1867d110000000175227c9100000001050a392100000001df713231000000019af1018100000000cd79de710000000088fb04e10000000088faf7c1000000000000000,0x31209080000000000000000000000800000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,13,23],⟨[0,1,2],[3]⟩⟩,[(38830,.vote 1 2),(1691,.vote 3 4),(18484,.vote 4 5),(14300,.vote 5 6),(11724,.vote 6 7),(253,.successor 3),(2322,.both 5 6),(4562,.both 6 7),(7834,.late 3 8)],0x100000007eb89d1c10000000763dffbc100000007294ada5100000007ee93632100000006b534d4e10000000659bd4fa100000005efabcbc100000004c5b2cfe100000004172a420100000003113e90e1000000026c4e412100000002da012b61000000022b78ff0100000002a9c1036100000002870295c100000001b44ddc2100000001226e64a100000000ce69694100000001f341df8100000001abee064100000000d5f9a441000000008ea62c81000000008ea1ad41000000000000000,0x420908000000000041002000000002,6⟩,
  ⟨⟨[0,0,1,1,7,7,13,23],⟨[0,1,2,3],[]⟩⟩,[(2202,.height 5),(2202,.height 6),(2202,.height 7),(74870,.vote 1 2),(4139,.vote 2 3),(6306,.vote 4 5),(2280,.vote 5 6),(5801,.vote 6 7)],0x10000000570b0520100000004d939e801000000064d30130100000004d3307f0100000004b3b08801000000041630b501000000035f3a540100000002d7d820010000000236ff5e0100000001b8ff820100000001f7ff70010000000179ff94010000000275ff4c0100000001f7ff7001000000013affa60100000000bcffca01000000007dffdc0100000001b8ff82010000000179ff940100000000bcffca01000000007dffdc01000000007dffdc01000000000000000,0x102010005000e00,7⟩,
  ⟨⟨[0,0,1,1,7,7,13,31],⟨[0,1],[2]⟩⟩,[(36355,.vote 1 2),(19157,.vote 4 5),(16174,.vote 5 6),(11855,.vote 6 7),(2521,.both 5 6),(4697,.both 6 7),(9240,.late 2 8)],0x100000009b3837b8100000008ab27b381000000081d1fc28100000007a8190cd100000009c7f42bf10000000845448cf100000007d597f13100000007516390e1000000058cc73a310000000517b6690100000003dfae41f1000000032ea07f91000000037175679100000002ca482e810000000349b6f3910000000312f1bde1000000021f33de91000000018fce50510000000117b4eca100000001d097a321000000009ade5541000000009adaf8a1000000000000000,0x424200000000000000000000112000000000002,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated45 : group45.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group46 : List Query := [
  ⟨⟨[0,0,1,1,7,7,13,31],⟨[0,1,2],[3]⟩⟩,[(41756,.vote 1 2),(17739,.vote 4 5),(14034,.vote 5 6),(10042,.vote 6 7),(2680,.both 5 6),(4992,.both 6 7),(8757,.late 3 8)],0x10000000806426401000000077fa7152100000007115aee810000000926e47a2100000007b86b6b010000000752143f2100000006d3a607010000000511011d8100000004b30813010000000367604b8100000002c9a516010000000310a74c81000000027d6b6f0100000003155b1b2100000002e9348c8100000001f550a541000000014da6650100000000ec6e0e0100000001edbde90100000000a48f530100000000a49f4301000000000000000,0x1090800000004480000002,6⟩,
  ⟨⟨[0,0,1,1,7,7,13,31],⟨[0,1,2,3],[]⟩⟩,[(2419,.height 5),(2419,.height 6),(2419,.height 7),(74686,.vote 1 2),(4553,.vote 2 3),(7013,.vote 4 5),(2211,.vote 5 6),(4280,.vote 6 7)],0x100000005e0b9f601000000053f3da10100000006d2f475810000000533b4bf8100000005111a1b01000000046414e48100000003abe4cb010000000312f79f81000000026edf910100000001e474ff010000000229aa4801000000019f3fb60100000002b414da010000000229aa4801000000015a0a6d0100000000cf9fdb01000000008a6a9201000000019f3fb601000000008a6a9201000000008a6a9201000000000000000,0x4080040,6⟩,
  ⟨⟨[0,0,1,1,7,7,13,39],⟨[0,1],[]⟩⟩,[(3534,.height 6),(6838,.height 7),(48092,.vote 1 2),(7239,.vote 3 4),(29400,.vote 4 5),(2069,.vote 5 6),(2828,.nested 4 5)],0x10000000986a66f01000000085de7a30100000008340c4e010000000796d5b90100000009127a718100000006c0fcd98100000006988c110100000005ac7846810000000407bdfa01000000037b10cb01000000061c76ee0100000004a9a5bb010000000380d0f60100000002e5dcfe0100000004083a7d010000000358d1b40100000001a9173e0100000002e5ef4d810000000187460401000000032902ef0100000001f99d4181000000012f535e0100000000ca37940100000000ca463a01000000000000000,0x38ed77650c00000000063300000000001e3b4eecb0c00000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,13,47],⟨[0,1],[]⟩⟩,[(2668,.height 6),(7634,.height 7),(50608,.vote 1 2),(4406,.vote 3 4),(32549,.vote 4 5),(2134,.nested 4 5)],0x100000009154f8a8100000007ee91708100000007d3b67081000000070571438100000008cfc7dbc100000006824ba7c10000000663c2e201000000056ad10641000000048254ca0100000003775ff80100000005d1817a0100000004592e5d810000000407995b0100000002e0db410100000004b39e388100000003e8789b0100000002151f7e0100000002e0d2194100000001b4d22c01000000017d9fec410000000098aa08010000000098a2b501000000000000000,0x69b4d23800000000120000000000634edadaa1c00000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,13,55],⟨[0,1],[2]⟩⟩,[(48959,.vote 1 2),(3588,.vote 3 4),(30007,.vote 4 5),(9792,.vote 6 7),(73,.late 2 7),(7581,.late 2 8)],0x100000007e955d701000000070e5a45010000000666a92d51000000065c9210010000000735e1db4100000005f591a781000000056b438f01000000051a961581000000051ba16b010000000439b21001000000051ba16b010000000439b210010000000442bc84010000000367c0f201000000049fb679c1000000043c788301000000028aaeb501000000028aaeb50100000001b1c9ce01000000000644010100000000042d5601000000000000000,0x240000000000000120000000004200000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,13,55],⟨[0,1,2],[]⟩⟩,[(1450,.height 6),(6350,.height 7),(49259,.vote 1 2),(7141,.vote 3 4),(35376,.vote 4 5),(424,.vote 6 7)],0x100000006e6d0330100000006c751f1810000000629daaa0100000007473dbf010000000588ebef0100000005742de00100000004a9c30701000000033e537a010000000314d75c0100000004be8116010000000314d75c01000000025f2a92010000000235ae740100000004420cbc01000000038c5ff2010000000221065e010000000221065e01000000016b599401000000007c745a010000000052f83c01000000000000000,0xa7546000000000234ed5180000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,13,63],⟨[0,1],[2]⟩⟩,[(59884,.vote 1 2),(29882,.vote 4 5),(552,.vote 6 7),(494,.late 2 7),(9188,.late 2 8)],0x100000008f3adec0100000007deacd60100000007310bb9c100000006c9abc001000000085edaaf4100000006c9abc0010000000634d8834100000005b4aaaa01000000049fa99401000000038aa87e01000000049fa99401000000038aa87e01000000038aa87e010000000275a768010000000594664b4100000005225a9c0100000003149cc40100000003149cc401000000020dbdd801000000001c445401000000000000000,0x8000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,13,63],⟨[0,1,2],[]⟩⟩,[(3,.height 6),(7277,.height 7),(47602,.vote 1 2),(7091,.vote 3 4),(34845,.vote 4 5),(3182,.vote 6 7)],0x100000006fbb16a0100000006e761f381000000067c90fb0100000007523de88100000005b1ad488100000005b1a24c0100000004e164f881000000042b4f72010000000356aed40100000004e16ff5010000000356aed40100000003618b9701000000029143470100000004e12e0a010000000410fbb3010000000270970501000000027097050100000001a064ae0100000000002bf201000000000000000,0x1348c01000000008e9180000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,13,77],⟨[0,1],[]⟩⟩,[(20496,.height 7),(20285,.vote 4 5),(15674,.vote 5 6),(2553,.both 1 2),(5922,.successor 3),(7895,.nested 4 5),(16548,.both 5 6),(10627,.successor 6)],0x100000012d4ec8c9100000011825e78e100000012a68964e10000000f712878c100000010aec242f10000000dc22f2fe1000000118c07a0610000000e56abfe0100000008d2f91fc100000007b887388100000008d2f163c1000000075a5c060100000004697b8b41000000034f1437810000000dda82ae510000000b0790c0610000000583caaa210000000583c0ff210000000234b56e0100000008b923a7a1000000069e24c5810000000234b980810000000234b1c481000000000000000,0x2989100000,5⟩,
  ⟨⟨[0,0,1,1,7,7,13,79],⟨[0,1],[]⟩⟩,[(20269,.height 7),(20337,.vote 4 5),(15700,.vote 5 6),(3155,.both 1 2),(5856,.successor 3),(7808,.nested 4 5),(16365,.both 5 6),(10509,.successor 6)],0x1000000126aa82ab1000000112f328b210000001298422f210000000f4546eed100000010861baff10000000d79c69d610000001180fe3a810000000e2e043da100000008b9df35b100000007a29f0b6100000008b9e1bc9100000007458f8d51000000045cf03c910000000345b299210000000e3b50af210000000ae8556ed100000005742ab76100000005742de001000000022e78c001000000068b653241000000022e763921000000022e78c001000000000000000,0x2989100000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated46 : group46.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group47 : List Query := [
  ⟨⟨[0,0,1,1,7,7,13,95],⟨[0,1],[]⟩⟩,[(17359,.height 7),(38934,.vote 4 5),(23472,.vote 5 6),(3621,.successor 3),(10118,.both 5 6),(6497,.successor 6)],0x1000000125d1c128100000010d40ff48100000010d40ff4810000000e9118ab610000000fef61aef10000000dfec16e010000000f9d11f9c10000000d5a2468c100000009b60ecda1000000087f2dfb410000000611c55c8100000004daf65bb100000004db04efe100000003a4378dc10000000bf9089f8100000009b61156610000000611cc553100000003a44afe01000000026d875401000000026d8289c1000000000000000,0x24200000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,13,111],⟨[0,1],[]⟩⟩,[(18158,.height 7),(29354,.vote 1 2),(15096,.vote 4 5),(16640,.vote 5 6),(5188,.both 1 2),(10376,.nested 4 5),(5188,.successor 5)],0x10000000ffcbb25410000000e9490e28100000010e64912810000000e7ebf2c01000000115c2385810000000d217dc4810000000f7335f4810000000d0bac0e0100000008b272b401000000073f5f96010000000b9898f00100000009a9d4c80100000005cc4c78010000000459395a010000000c8d0fb8810000000a2585d2010000000459395a01000000073f5f960100000002e6263c0100000002e6263c01000000000000000,0x820000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,13,127],⟨[0,1],[]⟩⟩,[(18085,.height 7),(34738,.vote 4 5),(47177,.vote 5 6)],0x1000000143628f6010000001230be77010000001230be7701000000102b53f8010000001230be7701000000102b53f801000000102b53f8010000000e25e979010000000c207efa010000000a1b147b010000000a1b147b010000000815a9fc010000000815a9fc0100000006103f7d010000000c207efa010000000a1b147b0100000006103f7d0100000006103f7d01000000040ad4fe01000000000000000,0x100000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,15,2],⟨[0,1],[]⟩⟩,[(9883,.height 7),(17213,.vote 4 5),(20409,.vote 5 6),(46591,.vote 6 7),(79,.successor 3),(1020,.nested 4 5),(2138,.both 5 6),(2667,.nested 6 7)],0x10000000b6c16cfc10000000a4084bf810000000a1a5de701000000091c3815610000000a4056956100000009447513c1000000091e4e3b4100000008292c96c100000006a47440a100000005b1754fc10000000574fdd4e1000000045d9110c10000000475a52de10000000382b2cac10000000309b532c1000000022ed4d481000000022ed0a401000000019ce72001000000028d1f9fc10000000230011f8100000001da28056100000002026503c100000001b59016c100000000ff4b50a100000000dabfefc100000000f320c6c100000000b64f9ff1000000006d635de10000000048e48ac100000000dae276810000000048f6da410000000048f4c201000000000000000,0x2e890400c40400200000400001000010000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,15,3],⟨[0,1],[]⟩⟩,[(9156,.height 7),(17318,.vote 4 5),(21114,.vote 5 6),(48585,.vote 6 7),(51,.successor 3),(661,.nested 4 5),(1386,.both 5 6),(1729,.nested 6 7)],0x10000000ab009e88100000009b7e8ca41000000099f2d00c100000008abc5446100000009b7e06ee100000008c5ee430100000008ad32798100000007bf9fef410000000674ec69210000000588c8f7c10000000512d446a1000000040f0f1641000000046d5ad36100000003813945c100000002957997c100000002079aae810000000207887d0100000001a8f9f201000000016b0710410000000133608361000000014d898201000000011bb8274100000000a5819a21000000008ddb21c1000000009d96fa8100000000762fd1110000000046e9f661000000002f4561c1000000008de80201000000002f505e41000000002f474581000000000000000,0x2f7c4b0c086002400800800800000400000180000000004000000000100000000000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,15,5],⟨[0,1],[]⟩⟩,[(9065,.height 7),(35622,.vote 1 2),(11312,.vote 4 5),(11582,.vote 5 6),(22045,.vote 6 7),(138,.successor 3),(1792,.nested 4 5),(3756,.both 5 6),(4687,.nested 6 7)],0x100000009790db3810000000879a6668100000008bcb2b50100000007a896fc8100000009ab4ecb4100000007ac80314100000007ef8c7fc100000006eb3c3b01000000052d82ac81000000047026f381000000049adc5d4100000003b2c5570100000003329adc8100000002753e2c010000000319ccddc100000001d95c686100000001d95b330100000000fa82dc0100000003d824690100000003414a1e8100000003883fa1c1000000030130cb0100000001c0b8aa8100000001809e5f8100000001ab53c94100000001407e310100000000c053b68100000000803874010000000180876f0100000000802d778100000000802c8001000000000000000,0x324004100000010000000000648040400000100000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated47 : group47.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group48 : List Query := [
  ⟨⟨[0,0,1,1,7,7,15,7],⟨[0,1],[]⟩⟩,[(5868,.height 7),(31187,.vote 1 2),(1300,.vote 3 4),(17601,.vote 4 5),(14070,.vote 5 6),(27271,.vote 6 7),(36,.successor 3),(467,.nested 4 5),(979,.both 5 6),(1221,.nested 6 7)],0x10000000702dfb391000000065c04db91000000065c04db9100000005d672748100000006d455228100000005869f728100000005869f728100000004eff579610000000417827f110000000381de0ba1000000033fba0b71000000029962b7e100000002cad174b100000002352da46100000001b0f37da1000000014cbb63c1000000014cb557010000000109e74a010000000129e1a78100000000c85851610000000074d8fc110000000064282da1000000008590cbf10000000053779c9100000000320f3bb100000000215f106100000000643b204100000000216a0ce10000000021670681000000000000000,0xf7200e2e00500e0004000c00000f7201c5c00b8070003800001c000000ff998078f8105c03c001c0000003dc8210301806000c00003fe66030f002c06018000380000002,9⟩,
  ⟨⟨[0,0,1,1,7,7,15,9],⟨[0,1],[]⟩⟩,[(6803,.height 7),(26367,.vote 1 2),(44816,.vote 2 3),(1449,.vote 4 5),(17701,.vote 6 7),(507,.nested 4 5),(1062,.both 5 6),(1294,.nested 6 7)],0x1000000069d4e3b0100000005daab92010000000513df8691000000045566400100000005f3f901c1000000045c30eac1000000045c30eac1000000039864a14100000003b240e381000000030760fe0100000003b2646b2100000003077f72410000000333785a61000000029ab51ac100000001f06d06410000000183acd5810000000183c12301000000013b3a3e010000000137f1567100000000db637d7100000000db637d7100000000b53452f1000000005a986521000000005aa515910000000024409ec1000000006cb60a010000000024394bc10000000024437281000000000000000,0xb018c80c3b8d836c1104c0a20594002000000160201805802000160318170dc5831fa444160a40ea002c000400001602030080000002,9⟩,
  ⟨⟨[0,0,1,1,7,7,15,11],⟨[0,1],[2]⟩⟩,[(26166,.vote 1 2),(31872,.vote 2 3),(4113,.vote 4 5),(7385,.vote 6 7),(3223,.nested 4 5),(6755,.both 5 6),(8229,.nested 6 7),(12257,.late 2 8)],0x10000000a68ee7531000000090a418231000000084dd97ed100000007d0d677e10000000a9b005cb1000000089a0e7a110000000767eef7310000000733fc1b71000000050944409100000004806fd591000000050949e9010000000480748c910000000307c9a13100000002b36ff26100000004808b4cd100000002403ec8910000000240437fa100000000e67be80100000005735b006100000004808695c100000002403a119100000002403ec89100000000e678226100000002b38d224100000000e6831ee100000000e686e481000000000000000,0x1101100222080000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,15,11],⟨[0,1,2],[3]⟩⟩,[(36654,.vote 1 2),(27405,.vote 2 3),(3314,.vote 4 5),(6811,.vote 6 7),(2731,.nested 4 5),(5724,.both 5 6),(6974,.nested 6 7),(10387,.late 3 8)],0x100000007a1d539c100000007022bc5a100000006983a93c100000008fcbc8d01000000074a0caf2100000006469fae01000000061a99a961000000044491f44100000003d09ae381000000044492bec100000003d09b8c41000000029170ca410000000249f3228100000003d09f776100000001e848dde100000001e84986a100000000c34b1e01000000049e8328c100000003d0b5b20100000001e85f188100000001e85fc14100000000c35ce681000000024a01418100000000c355938100000000c3561a81000000000000000,0x11011000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,15,11],⟨[0,1,2,3],[]⟩⟩,[(3475,.height 7),(74078,.vote 1 2),(12169,.vote 2 3),(1109,.vote 4 5),(4008,.vote 6 7),(914,.nested 4 5),(1915,.both 5 6),(2333,.nested 6 7)],0x1000000028daee1510000000234d3b4c100000003371ecc710000000270477a71000000024ee7c6f1000000020ac35b11000000016d80ce110000000146b61791000000016d913ac10000000146c3c77100000000dbf49cb100000000c40995610000000146baab7100000000a358c1d100000000a36671c10000000041588401000000018b9294810000000146bab72100000000a358cd9100000000a3667d710000000041588d6100000000c4099ec1000000004154e3e100000000415fd701000000000000000,0x1229f8300610003c0911a105085041e000000,9⟩,
  ⟨⟨[0,0,1,1,7,7,15,13],⟨[0,1],[2]⟩⟩,[(43382,.vote 1 2),(10726,.vote 4 5),(8302,.vote 5 6),(6976,.vote 6 7),(3239,.nested 4 5),(6788,.both 5 6),(8270,.nested 6 7),(12318,.late 2 8)],0x10000000ad6e014c10000000976745ac100000008b91c4d81000000083b7999410000000c0170da8100000009fdf173c100000009b6e70b81000000090c63b401000000052fc03441000000056dd04b81000000050fc2e5c1000000048639c301000000030bb2abc100000002b6e8bf8100000004862f1ae1000000024310afa100000002431feba100000000e7a0e00100000005a4931b81000000056de0340100000002b6edab81000000024327930100000000e7a6ff8100000002b6eb358100000000e79fac8100000000e7abdc81000000000000000,0x2424000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated48 : group48.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group49 : List Query := [
  ⟨⟨[0,0,1,1,7,7,15,13],⟨[0,1,2],[3]⟩⟩,[(47535,.vote 1 2),(9763,.vote 4 5),(7316,.vote 5 6),(6141,.vote 6 7),(3094,.nested 4 5),(6484,.both 5 6),(7900,.nested 6 7),(11767,.late 3 8)],0x1000000090a21f0810000000855421ae100000007dd3dac410000000b77fbe0e1000000098b8b8c810000000947ae60e100000008a4cb258100000004f465e0c1000000052fab9f8100000004d5d4448100000004526f346100000002e8daea410000000297d8ee810000000452551801000000022925f821000000022936ecc100000000dd4582010000000563f597e1000000052fb51d810000000297db19810000000229416f6100000000dd4dea810000000297cb5e0100000000dd3f448100000000dd4cd501000000000000000,0x2424000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,15,13],⟨[0,1,2,3],[]⟩⟩,[(7308,.height 7),(78510,.vote 1 2),(2756,.vote 4 5),(339,.vote 5 6),(232,.vote 6 7),(1921,.nested 4 5),(4027,.both 5 6),(4906,.nested 6 7)],0x10000000536278b21000000047b4776d1000000065f40861100000004bd15be1100000004ece69d41000000042dc4ac3100000002d905da010000000282f47ca100000002cf4b5811000000027457fb910000000193d70221000000016187419100000002af296f1100000001579b955100000001578e22610000000089718c01000000035cff548100000002cc38b9a100000001661e8271000000015784b1f1000000008969fee1000000019c49334100000000897151e10000000089668f81000000000000000,0x66160840,6⟩,
  ⟨⟨[0,0,1,1,7,7,15,15],⟨[0,1],[2]⟩⟩,[(40687,.vote 1 2),(11400,.vote 4 5),(9037,.vote 5 6),(7780,.vote 6 7),(3290,.nested 4 5),(6895,.both 5 6),(8400,.nested 6 7),(12512,.late 2 8)],0x10000000b02955941000000099c9cb94100000008dc494541000000085cac0df10000000c31d8f7010000000a263b2b010000000965e7b7010000000930df24e10000000544aae4910000000583b4b12100000005242c03c10000000498790c310000000317fb6e3100000002c1dbf06100000004987510b1000000024c35f471000000024c4317c100000000eb4a60010000000583b5a4e100000002c1d59121000000024c3f1c3100000000eb47306100000002c1e013c100000000eb47306100000000eb51b301000000000000000,0x1211000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,15,15],⟨[0,1,2],[3]⟩⟩,[(47118,.vote 1 2),(10050,.vote 4 5),(7858,.vote 5 6),(6936,.vote 6 7),(2966,.nested 4 5),(6217,.both 5 6),(7574,.nested 6 7),(11281,.late 3 8)],0x100000008aa7d174100000007fd15b1e1000000078a0649110000000afeb1b3210000000926981281000000087930ad21000000084960792100000004bff1d97100000004f8cd9fe100000004a29560410000000424a62cc100000002ca027ed1000000027c5fdba10000000424c0b75100000002125bc7c10000000212538cc100000000d41dc20100000004f8e97121000000027c7459e100000002125bc7c100000000d42457a1000000027c7c6a4100000000d42baaa100000000d4251501000000000000000,0x12110000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,15,15],⟨[0,1,2,3],[]⟩⟩,[(4927,.height 7),(76387,.vote 1 2),(4800,.vote 2 3),(2354,.vote 4 5),(848,.vote 5 6),(3367,.vote 6 7),(1295,.nested 4 5),(2715,.both 5 6),(3307,.nested 6 7)],0x100000003c068e9f100000003426b452100000004a8a23251000000038eb55851000000038eb55851000000032e1490b10000000213291b1100000001f3b97951000000020648910100000001cf465f910000000137ead9310000000115fe8a6100000001cf55115100000000e7b5fa5100000000e7a748a1000000005cb278010000000217fecc41000000010bfb4d5100000000e7883391000000005c999a610000000115f7fc41000000005cabe9e1000000005ca02881000000000000000,0x440618580c00,8⟩,
  ⟨⟨[0,0,1,1,7,7,15,23],⟨[0,1],[2]⟩⟩,[(28550,.vote 1 2),(4932,.vote 3 4),(20351,.vote 4 5),(19452,.vote 5 6),(18583,.vote 6 7),(64,.successor 3),(591,.both 5 6),(1161,.both 6 7),(6315,.late 2 8)],0x1000000080bfbe101000000075924300100000006b8a97db100000006cf5f340100000007126862d1000000060dcae5f100000005acb900d1000000055fe083a100000004984f221100000003f056844100000003ad9f75d100000003080c89510000000323ee7111000000027bea8441000000021791e7410000000174671d6100000001bcd01251000000012bcc0ca1000000007f04f5e1000000006cf25e6100000000367051810000000024526b0100000000244d8861000000000000000,0x1ff02209000000104000000000000000000fe00000000000000ffe20400000010001c00000000,16⟩,
  ⟨⟨[0,0,1,1,7,7,15,23],⟨[0,1,2],[3]⟩⟩,[(33224,.vote 1 2),(4873,.vote 3 4),(18924,.vote 4 5),(18194,.vote 5 6),(17287,.vote 6 7),(62,.successor 3),(566,.both 5 6),(1111,.both 6 7),(5760,.late 3 8)],0x100000006bb7a5731000000061e0f2d9100000006333684c1000000066f80b5910000000581ffd991000000052975e99100000004e3b1ed01000000042cfea1210000000394382e21000000035477d24100000002be124dd100000002d8cdde0100000002401243e100000001e847fa1100000001543990e100000001915cf6b1000000010eb0c161000000007993fc51000000006825ea01000000003413fa910000000022b0c1210000000022c467c1000000000000000,0x3fc0882400000000000000000000003fe24208000000000f00000000002,14⟩,
  ⟨⟨[0,0,1,1,7,7,15,23],⟨[0,1,2,3],[]⟩⟩,[(502,.height 5),(502,.height 6),(1542,.height 7),(72897,.vote 1 2),(15814,.vote 2 3),(1130,.vote 3 4),(1455,.vote 4 5),(502,.vote 5 6),(5657,.vote 6 7)],0x1000000021a9dbe0100000001d1c64801000000026375340100000001d1c6480100000001d1c648010000000188eed2010000000176d026010000000139f0a7010000000133c9f20100000000f94f3e010000000107ac000100000000cd314c0100000000cc29a0010000000091aeec01000000008459d60100000000583be4010000000064894e0100000000562c8c01000000002b164601000000001cb98401000000001cb98401000000000000000,0x3ff7ff7fefe3301800106efc0080201010a30a4c0f4c3d302e8e1c9816a1c0f82f80100820008002,15⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated49 : group49.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group50 : List Query := [
  ⟨⟨[0,0,1,1,7,7,15,31],⟨[0,1],[2]⟩⟩,[(35139,.vote 1 2),(18224,.vote 4 5),(19989,.vote 5 6),(17646,.vote 6 7),(394,.both 5 6),(735,.both 6 7),(7873,.late 2 8)],0x1000000096b5a9641000000088a1b03410000000811164be100000007a9af8a61000000090bbdbab100000007c2434c1100000007493e94b100000006e437998100000005e5883021000000051b50b2a100000004ea81c3810000000416e7b4d1000000042160d5e1000000034f52736100000002a2b5b6d100000001cbef44e10000000266347e31000000019b87e4610000000048b90581000000001842aaa1000000001833b041000000000000000,0x7881200100e0003010000001e0000040007c01210c0400f00000001e000000002,9⟩,
  ⟨⟨[0,0,1,1,7,7,15,31],⟨[0,1,2],[3]⟩⟩,[(40618,.vote 1 2),(16959,.vote 4 5),(18095,.vote 5 6),(15988,.vote 6 7),(415,.both 5 6),(773,.both 6 7),(7152,.late 3 8)],0x100000007b8586001000000074a68d60100000006ec98f8310000000831c5bb31000000070677a5310000000698881b31000000063d37c6a100000005519c87d1000000049d3c43c10000000469e1065100000003aba14c9100000003b6a0177100000002fa007ec10000000264de7e0100000001a33e78e1000000022523b411000000017042a421000000004c74576100000000197b368100000000197dea61000000000000000,0x710520040100300000000780240301000f000000002,9⟩,
  ⟨⟨[0,0,1,1,7,7,15,31],⟨[0,1,2,3],[]⟩⟩,[(1368,.height 5),(1368,.height 6),(1368,.height 7),(78625,.vote 1 2),(12691,.vote 2 3),(2677,.vote 4 5),(1903,.vote 6 7)],0x100000002ff1ed001000000028c50300100000003709f74010000000285ca44010000000285ca440100000002105fac0100000001efc21001000000018763500100000001603fc8010000000111f8b80100000001391c400100000000ead5300100000001391c400100000000c3b1a80100000000756a9801000000004e47100100000000c3b1a801000000004e471001000000004e471001000000000000000,0x8040240480087800,9⟩,
  ⟨⟨[0,0,1,1,7,7,15,39],⟨[0,1],[]⟩⟩,[(2023,.height 6),(7086,.height 7),(48036,.vote 1 2),(7051,.vote 3 4),(33342,.vote 4 5),(845,.vote 5 6),(1618,.nested 4 5)],0x100000008b97d318100000007b4e0e28100000007b4e0e281000000070972a7810000000845140bc1000000063bdb6dc1000000063bdb6dc10000000542d1c441000000035ee270010000000325018b01000000044be7ed81000000039e4e664100000002b6db4d01000000027cfa680100000003b039310100000002039d1201000000027cebc201000000019576d40100000001cef4d88100000001215b514100000000ada2af010000000073c1ca010000000073ba7701000000000000000,0x38ed774d2600000000018e98000000000071daeed6d53800000004000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,15,47],⟨[0,1],[]⟩⟩,[(5,.height 6),(7575,.height 7),(43541,.vote 1 2),(8141,.vote 3 4),(38335,.vote 4 5),(2400,.vote 6 7),(4,.nested 4 5)],0x1000000082ac8b9010000000751eb25010000000751eb250100000006bc395e01000000079500f90100000005e345d10100000005e345d101000000050a6f9001000000043174b0010000000358a5c2010000000359bc14010000000280b9e1010000000358e05a01000000028002c601000000043b70d7010000000289f0470100000001b204660100000001b171ea010000000000b71b010000000000493e010000000000493e01000000000000000,0x18d3b4d23801c00000000569200000000031a9ed348e002000008000000,8⟩,
  ⟨⟨[0,0,1,1,7,7,15,55],⟨[0,1],[2]⟩⟩,[(8842,.vote 3 4),(63840,.vote 4 5),(1561,.late 2 7),(17692,.late 2 8),(8065,.slope 6 7)],0x10000000fd8baf3010000000db1e5c4010000000c58a122a10000000bd5a6d2010000000b42feeb610000000a8e17d7010000000966262821000000086742a801000000052cff38010000000419984a0100000007de8f8a010000000419984a0100000003062a090100000001f2c31b010000000561274501000000033a4ac301000000033a4ac3010000000226dc8201000000033a34ca010000000226cddc01000000000000000,0xe3342000000e3300000000000800000000000000000000,7⟩,
  ⟨⟨[0,0,1,1,7,7,15,55],⟨[0,1,2],[3]⟩⟩,[(17282,.vote 1 2),(7552,.vote 3 4),(52643,.vote 4 5),(1461,.late 3 7),(14528,.late 3 8),(6534,.slope 6 7)],0x10000000b7cfd11010000000a5e4123a100000009d3e5d3010000000b7899d92100000008db79a20100000007e5b3fb21000000071206b3010000000463ddf601000000037f20d50100000006ac782a01000000037f20d501000000029a6b070100000001b5ade60100000004778d060100000002ae216a0100000002ae216a0100000001c96b9c0100000002ae37630100000001c97a4201000000000000000,0x389a1000001100000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,15,55],⟨[0,1,2,3],[]⟩⟩,[(2209,.height 6),(3449,.height 7),(78509,.vote 1 2),(15213,.vote 4 5),(620,.slope 6 7)],0x100000003fbd2b501000000035f57a00100000004959b1d810000000351da41810000000351da418100000002aff9d381000000027fc0db0100000001fe066801000000027fc0db0100000001fe06680100000001dde06d0100000001685889010000000194b1130100000000f2d0a50100000000f2d0a50100000000a1e06e0100000000f2d0a50100000000a1e06e01000000000000000,0x2030c401c401c4030000,9⟩,
  ⟨⟨[0,0,1,1,7,7,15,63],⟨[0,1],[2]⟩⟩,[(9678,.vote 1 2),(61883,.vote 4 5),(4099,.late 2 7),(17593,.late 2 8),(6747,.slope 6 7)],0x100000011b279c2010000000f45dcce010000000db5bda7c10000000cedefc0010000000f255f86e10000000cba3801010000000b6cc8b6810000000a4d9b0d010000000859e63f0100000005ed494b010000000859e63f0100000005ed494b0100000005ed494b010000000380ac5701000000060f88620100000003a2eb6e0100000003a2eb6e01000000026c9cf401000000026c9cf401000000000000000,0x842000000000000000000000000000000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated50 : group50.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group51 : List Query := [
  ⟨⟨[0,0,1,1,7,7,15,63],⟨[0,1,2],[3]⟩⟩,[(62261,.vote 1 2),(25770,.vote 4 5),(4649,.vote 6 7),(49,.late 3 7),(7272,.late 3 8)],0x10000000686e0a10100000005ffd65a2100000005b583f30100000006e7a8c82100000005b54822810000000544bf922100000004e3d3878100000004628b9501000000038413ec0100000004628b9501000000038413ec0100000003a49b8f0100000002d326f40100000004104498010000000270292801000000027029280100000001a01b70010000000002cdc601000000000000000,0x10000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,15,63],⟨[0,1,2,3],[]⟩⟩,[(1863,.height 6),(4151,.height 7),(77933,.vote 1 2),(14908,.vote 4 5),(1144,.slope 6 7)],0x1000000043bfd77010000000395a9e00100000004df72ec810000000387533881000000038753388100000002db435e8100000002b39cbc010000000206fd540100000002b39cbc010000000206fd54010000000208643701000000015c545d0100000001ae27a101000000010217c701000000010217c70100000000ac0fda0100000000ac0fda01000000000000000,0x21138cb100c000,8⟩,
  ⟨⟨[0,0,1,1,7,7,15,79],⟨[0,1],[]⟩⟩,[(18537,.height 7),(1371,.vote 1 2),(27780,.vote 4 5),(34320,.vote 5 6),(437,.successor 3),(5671,.nested 4 5),(11885,.both 5 6)],0x10000001041eda9810000000e3c154d810000000e3c154d810000000c5ec98a510000000f7fe28a410000000d3f33ecc10000000d3f33ecc10000000b93e79521000000079dfa28b100000006d31ed461000000079e0bc61100000006d33071c10000000472c9e39100000003a7f530210000000b1ec73cf10000000728cf7a610000000728e57f210000000424b2160100000004c0ba1ac100000001958d7f2100000001959f1c81000000000000000,0x51c14c10000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,15,95],⟨[0,1],[]⟩⟩,[(13265,.height 7),(17925,.vote 1 2),(30347,.vote 4 5),(23000,.vote 5 6),(2767,.successor 3),(7731,.both 5 6),(4965,.successor 6)],0x10000000e0870e5c10000000cdc173fc10000000cdc173fc10000000b21ab34310000000d0a8d26810000000ab1d9da810000000ab1d9da810000000a34109c61000000076bcbcb51000000067e3c80a100000004a366664100000003b5e03f1100000003b5ec627100000002c86864e1000000076b9bdf3100000004a344f39100000002c8650c0100000001daee080100000001dae2bae1000000000000000,0x8a6000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,15,111],⟨[0,1],[]⟩⟩,[(16524,.height 7),(31895,.vote 4 5),(42450,.vote 5 6),(7894,.nested 4 5),(1236,.successor 5)],0x1000000107b64cb810000000ea2a367810000000ea2a367810000000d25b518010000000f139018810000000d3aceb4810000000d3aceb4810000000bbde0650100000008bc8c27010000000754b774010000000bf9b52ac10000000992b5978100000006d592a00100000005202df801000000085317150100000003e9ee2401000000070742f641000000036ac9500100000002349f7501000000000000000,0x48018000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,15,127],⟨[0,1],[]⟩⟩,[(13421,.height 7),(14149,.vote 1 2),(40742,.vote 4 5),(31688,.vote 5 6)],0x10000000effc766010000000d7fcd0f010000000d7fcd0f010000000bffd2b8010000000effc766010000000bffd2b8010000000bffd2b8010000000a7fd8610100000008ffde0a01000000077fe3b301000000077fe3b30100000005ffe95c0100000005ffe95c01000000047fef0501000000077fe3b301000000047fef0501000000047fef050100000002fff4ae01000000000000000,0x2000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,2],⟨[0,1],[]⟩⟩,[(8893,.height 7),(6439,.vote 2 3),(19062,.vote 3 4),(5286,.vote 5 6),(59714,.vote 6 7),(135,.both 3 4),(67,.successor 4),(135,.both 5 6),(269,.nested 6 7)],0x10000000a977333810000000997610b7100000008daab1bb100000007e336ce11000000086cd3ecc10000000775253f6100000007714c23e1000000067b23420100000005deca62d100000005c1c4470100000006dbf1c89100000004ddfd845100000003fc10d10100000003e33026e10000000212c91f3100000001fe0de6c100000001fe0de6c100000001ed782001000000004655d751000000003cffbf41000000002d564e1100000000201345f1000000001ccd589100000000295af9a10000000018cab121000000001ccd5891000000000c5134510000000014ad7cd100000000083fe6e10000000014bb387100000000084ae36100000000084ae361000000000000000,0x3ffddf7eb7fffffff730e07c3bd7ffffe40fc3861fc38707e1c387f0f0f03c0f03c077dbbfffffffffe8006080c1000efb75fff30207060381c0b000c003beddfffffffffffe8103040703816000c003beddfffffffffffe81030a01c0e005bc0017e000000,58⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated51 : group51.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group52 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,7],⟨[0],[1]⟩⟩,[(17040,.vote 4 5),(14318,.vote 5 6),(16274,.vote 6 7),(952,.successor 3),(4934,.nested 4 5),(10342,.both 5 6),(15558,.both 6 7),(20582,.late 1 8)],0x100000013a0937de1000000122dbacda100000011387bc3e100000011387bc3e10000000f2a25362100000011b76cade10000000fd78063810000000f6a92e4010000000dc92c660100000009a67369a100000008457fba0100000008bb1ec1c100000006e48c6a010000000583a9da210000000422bb4b0100000008427f879100000006e4a0c1d10000000372507f61000000037244d5710000000160e86dc100000008f60f484100000008458aaf0100000004d345e9810000000422c670c1000000049865788100000003724757a1000000021164c7c10000000160ea6f810000000422cb60810000000160f191c10000000160e83d01000000000000000,0x42080000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,11,9],⟨[0],[1]⟩⟩,[(16507,.vote 2 3),(9290,.vote 4 5),(4364,.vote 6 7),(3637,.nested 2 3),(6011,.nested 4 5),(14077,.both 5 6),(17714,.nested 6 7),(1586,.late 1 5),(26814,.late 1 8)],0x100000016081eb121000000146094cd0100000013029c32c100000011fe78bd410000000f8297a71100000017bcb7d1a100000013f9cd4be10000001315e670610000000ffcaf305100000009e28143b100000009e287d8e100000009e273f11100000009e273dcf100000005d10e0a9100000005d10f35a10000000d67ff51d10000000a2b9b7af10000000515d007610000000515bf60210000000208b4c801000000104e8a33810000000d6802d3010000000c6c4c82b10000000a2b9e66910000000515d2f3110000000515c24bc10000000208b71e210000000895d82871000000061a2e00c10000000208be71210000000208b11e81000000000000000,0x4810000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,11],⟨[0],[1]⟩⟩,[(19734,.vote 2 3),(8005,.vote 4 5),(5599,.vote 6 7),(3078,.nested 2 3),(6726,.nested 4 5),(14098,.both 5 6),(17176,.nested 6 7),(25584,.late 1 8)],0x1000000144c43b7e100000012ce032c21000000119152e2a100000010b52b05a10000000e7f0534c10000001508f1ce410000001280a6729100000010fe5380e10000000f089d50a100000009654befb100000009654fa741000000096541a37100000009654034e100000005a310d67100000005a31253110000000c326e9c2100000009658a976100000004b2c9df9100000004b2bd004100000001e11c10010000000c3273120100000009658e4ef100000004b2cd972100000004b2c0b7d100000001e11f094100000007c512756100000005a352cf8100000001e11f094100000001e114bd01000000000000000,0x400000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,13],⟨[0],[1]⟩⟩,[(19604,.vote 2 3),(12248,.vote 4 5),(8030,.vote 5 6),(10809,.vote 6 7),(4895,.nested 4 5),(10259,.both 5 6),(14553,.both 6 7),(19602,.late 1 8)],0x1000000114359994100000010160a94810000000f128843410000000f128843410000000d1a4caaf1000000116f55c8410000000f585ccc610000000f849dce010000000da1f4f02100000008477e8391000000082f0e670100000007e821ae9100000006d67f409100000004d2ce7cb1000000041a47acc1000000083541ac9100000006d67a9791000000036b3c56e1000000036b496761000000015e1c98a100000009680b7e51000000083470ecc1000000041a30a3e1000000036b37c301000000015e0e7b81000000041a457a41000000015e13ace1000000015e1e2081000000000000000,0x4120000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,15],⟨[0],[1]⟩⟩,[(38664,.vote 2 3),(6251,.vote 4 5),(394,.vote 5 6),(7967,.vote 6 7),(4638,.nested 4 5),(9721,.both 5 6),(13790,.both 6 7),(18574,.late 1 8)],0x10000000fc4b21e810000000ea73057410000000db14a14810000000db14a14810000000bd37f94510000000e0e690b110000000c1f177f910000000c0f0847d10000000a7fae07b1000000078934af91000000068b905f61000000077def1621000000067aa7e0d100000004920971d100000003e33062e100000007c70f3791000000067aae88c1000000033d57dcb1000000033d57fb31000000014bbd44c1000000069c767c81000000034e373381000000033d4eb4f1000000014bb5d96100000003e334c241000000014bbc38a1000000014bbc5101000000000000000,0x20200000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,23],⟨[0],[1]⟩⟩,[(18645,.vote 1 2),(2069,.vote 3 4),(23231,.vote 4 5),(22469,.vote 5 6),(19223,.vote 6 7),(185,.successor 3),(1694,.both 5 6),(3328,.both 6 7),(9156,.late 1 8)],0x10000000b8c3cd4c10000000a2ee8cfc100000009bafca44100000009b7777a2100000008d343c1110000000a711c5cc1000000086fc93ac1000000085aaa3e0100000007682019c1000000062c696221000000054a8e1e41000000048b8aa36100000003b0bbdec10000000400cb5761000000031efd02c100000003d300d58100000002ff5bfde1000000022b96d98100000001fb383401000000015b7a3801000000016c3d9e2100000001381f7641000000009c19cb6100000000680892c100000000680e50c1000000000000000,0xf8012410000000000000000fc0002400018007c00000000000000000,11⟩,
  ⟨⟨[0,0,1,1,7,7,11,31],⟨[0],[1]⟩⟩,[(15959,.vote 1 2),(51460,.vote 2 3),(5630,.vote 4 5),(9951,.vote 6 7),(2483,.both 5 6),(4627,.both 6 7),(9890,.late 1 8)],0x10000000b10c23831000000095dc7f77100000008dad92c3100000007cd5d1e2100000006ba3d9ad10000000782f84f110000000676f74ff100000006afcc41f100000005a903ef410000000584c2edc1000000049ee87bf1000000045827ef51000000039330f93100000003d50a47310000000319ce2b810000000423273631000000034ac27ca1000000024f6a503100000001cd74f17100000001409c6ee1000000017d6166c10000000098954dc10000000098856ae1000000000000000,0x80080000000200000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,39],⟨[0],[1]⟩⟩,[(30715,.vote 4 5),(14944,.nested 4 5),(7472,.successor 5),(16641,.late 1 7),(28190,.late 1 8),(2038,.slope 6 7)],0x10000002453202c0100000021a2038f610000001f50801f010000002010da4f010000001c87e55d010000001f10555d01000000199bb347010000001ab8b85d8100000016f6c228810000001185e98e010000000d89a9790100000015d31ebc01000000123818ca010000000d2876a90100000009de5ad38100000010489ff8010000000e9d12d80100000006435138010000000a70320801000000042ce0d0010000000dead285010000000a701fb88100000006433b3f01000000042cd22a01000000042ce0d001000000000000000,0x20000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated52 : group52.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group53 : List Query := [
  ⟨⟨[0,0,1,1,7,7,11,47],⟨[0],[1]⟩⟩,[(30748,.vote 4 5),(14936,.nested 4 5),(7468,.successor 5),(16631,.late 1 7),(28178,.late 1 8),(2040,.slope 6 7)],0x1000000244e605a01000000219d9a4fa10000001f4c616f01000000200cb8b1010000001c843219010000001f0c510b0100000019985cc9010000001ab542228100000016f3c11d8100000011e7efcb010000000d87d4b90100000017f280dfe100000012358cef010000000e0942448100000009dcec9d81000000104664ae010000000e9b1226010000000642757e010000000a6ec3d201000000042c4e54010000000a6ed62181000000042c5cfa01000000042c4e5401000000000000000,0x20000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,11,55],⟨[0],[1]⟩⟩,[(63120,.vote 4 5),(9963,.late 1 7),(21266,.late 1 8),(5651,.slope 6 7)],0x1000000186e5e2a01000000168e56382100000014f0e6230100000015fce70601000000129d37050100000014f0e62301000000117366c9010000001252c2f6010000000ed54aef010000000c8c2f56010000000a94c744010000000c8c2f56010000000a94c74401000000090eb74f0100000007257b2b010000000a787e0e0100000008b9be6101000000053c3f0701000000053c3f0701000000037d7f5a01000000053c290e01000000037d70b401000000000000000,0x3000000000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,63],⟨[0],[1]⟩⟩,[(59473,.vote 4 5),(8707,.late 1 7),(24115,.late 1 8),(7704,.slope 6 7)],0x100000019ad508e0100000017b4cc0fc10000001602450c01000000171bfbb30100000013903d60010000001602450c010000001257398a010000001341fc6a810000000f96f0e8810000000e0928a2010000000a5e1d20010000000e0928a2010000000a5e1d20010000000a5e1d200100000006b3119e010000000b01228601000000092b9cc5010000000580914301000000058091430100000003ab0b820100000003ab0b8201000000000000000,0x8000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,11,75],⟨[0],[1]⟩⟩,[(13989,.vote 5 6),(759,.successor 3),(314,.gap 4 6),(20665,.both 5 6),(21870,.late 1 5),(42403,.late 1 8)],0x10000002e604ad6c10000002a58e6a761000000271bb63ec1000000271bb63ec10000002002963e110000002b7924c76100000024a12d3c51000000244a440db10000001d8806ce510000001617dc23f1000000139d4646e10000001617ddef51000000138a8c34110000000c2d2ab55100000009b287fda100000024120f8d710000001d179aa9f1000000120b9d0c41000000120b9f4a81000000097a51b2010000001103e6f5710000000c657019c100000004f55f24a100000004f560f001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,11,79],⟨[0],[1]⟩⟩,[(13761,.vote 5 6),(762,.successor 3),(303,.gap 4 6),(20722,.both 5 6),(21942,.late 1 5),(42509,.late 1 8)],0x10000002e81108a110000002a76c3f7f100000027374e431100000027374e431100000020191f42b10000002b9780c74100000024bab5863100000024638ef8f10000001d9c8d5b3100000016275ab4e100000013aacfa2c1000000162759b9a10000001397e969210000000c358e17a100000009b910b041000000268d1a3d410000001d2b3097e1000000121792611100000012179127010000000980626e010000000c6e2d751100000004f8df794100000004f8de7e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,11,95],⟨[0],[1]⟩⟩,[(8253,.vote 5 6),(1097,.successor 3),(29851,.both 5 6),(60799,.late 1 8)],0x1000000321b2945310000002e35d44e910000002b304d6d310000002b304d6d3100000024843746210000002e728862a100000028249a6a1100000027a70f0831000000217883e8110000001fdd2e5ed10000001c485ed8a10000001630f4344100000013254020510000001189eb4cf10000000df51b10e10000002d8b4337e100000023a8847ad100000019f0b94d5100000014626b87010000000d96f25a010000000729a1e3e1000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,11,111],⟨[0],[1]⟩⟩,[(21928,.nested 4 5),(10964,.successor 5),(14366,.late 1 5),(52741,.late 1 8)],0x1000000372e8eed01000000332708f2e10000002fae9c94010000002fae9c94010000002a0530550100000032834f0a010000002b035cb1010000002b035cb1010000002559f0720100000017583f6f0100000012acff8c010000002559f072010000001f203e9b0100000012acff8c010000000e01bfa90100000024c9aada010000001f203e9b010000000e01bfa90100000017582d1f8100000009567fc6010000000956712001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,11,127],⟨[0],[1]⟩⟩,[(19905,.vote 4 5),(16960,.gap 4 6),(63135,.late 1 8)],0x1000000388d96350100000034c31e4861000000317f47a801000000317f47a8010000002a70f91b0100000033b56188010000002ca712fb010000002ca712fb010000002598c46e010000001c545c0101000000177c27540100000022040c41010000001c393a3401000000168989f40100000011607627010000002d40113d81000000244c87f081000000152aeba70100000018f56127010000000e1c9d1a01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,13,1],⟨[0],[]⟩⟩,[(18365,.height 7),(14942,.vote 4 5),(12055,.vote 5 6),(26884,.vote 6 7),(252,.both 1 2),(366,.successor 3),(4752,.nested 4 5),(9959,.both 5 6),(12426,.nested 6 7)],0x1000000134794b601000000126922440100000010c6cbb34100000010e3a283410000000e9a4f8ff100000011bf6036910000000f490fea810000000f8fc92fe10000000d467655e1000000094ae5819100000007f70c7a21000000086868b6c100000006a34491f1000000054f5f2b3100000003fb86566100000007fa429df100000006a33b2af10000000351946db10000000351a6fc810000000153d512010000000bfa80d3010000000a23a259410000000a4079294100000008a110bef10000000b1c36dc91000000094fd1198100000009968a5ee100000007f7220de100000004a57bc29100000003fb8d4421000000046ce980c10000000351afe4f100000001fdca7e310000000153dc326100000004f107ae9100000003fb8d76c10000000153d4df610000000153e3b801000000000000000,0xc0000000000000,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated53 : group53.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group54 : List Query := [
  ⟨⟨[0,0,1,1,7,7,13,2],⟨[0],[1]⟩⟩,[(15460,.vote 4 5),(12866,.vote 5 6),(23983,.vote 6 7),(867,.successor 3),(4494,.nested 4 5),(9418,.both 5 6),(14168,.both 6 7),(18744,.late 1 8)],0x100000011eecd974100000010e78e4f010000000fea6aed810000000faed4ce810000000dcf7f5da100000010314e24110000000e45bb25810000000e6d5721c10000000c8e04d54100000008c9dd3b61000000078868fbc100000007f3aa7d0100000006471769510000000505aab22100000003c43cbb4100000007859dbe810000000646fc70a100000003237cd411000000032394360100000001416d5f0100000009ffb4c48100000009a34812810000000829133221000000089f4efa0100000007884f59410000000464de6ee100000003c420dec1000000042f626001000000032385fbd100000001e21944a1000000014161fd4100000003c429618100000001415ce44100000001416f9901000000000000000,0x300000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,13,3],⟨[0],[1]⟩⟩,[(17389,.vote 4 5),(13615,.vote 5 6),(22072,.vote 6 7),(607,.successor 3),(5501,.nested 4 5),(5119,.both 5 6),(11388,.both 6 7),(6882,.late 1 6),(17427,.late 1 8)],0x1000000163b92c6a100000014af2716210000001396a44bc10000001366bf4a4100000010e7f3e6f1000000145b32be1100000011c7a4c1c100000011dd2c2e210000000f5e662de10000000ac221bd9100000009389ecaa100000009bbd5420100000007af350cf10000000625c5e5b1000000049c4db8e100000009695d468100000007af4b373100000003d7a37bd100000003d7a38c41000000018972eb810000000be765b24100000009fd6ec3310000000add1f9e0100000009389a7fe100000005610f8551000000049c460821000000051f7c7f8100000003d795c031000000024e2698f1000000018967e1e1000000049c62da4100000001897644610000000189765181000000000000000,0x80000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,13,5],⟨[0],[1]⟩⟩,[(8649,.vote 4 5),(1591,.vote 5 6),(10203,.vote 6 7),(11171,.both 1 2),(546,.successor 3),(7084,.nested 4 5),(14848,.both 5 6),(18527,.nested 6 7),(27382,.late 1 8)],0x10000001946f6f1a100000013447356d10000001340a8e9810000001a40d967a100000013c58b35c10000001675a3fd0100000010181bc74100000016609c1ff1000000105e2ec2a10000000cb6b943410000000a29d090210000000c892d394100000009e5834f2100000007eae12fc100000005f01f88810000000eea8d0ab100000009e57b950100000004f2bdca8100000004f2b7c90100000001faafea010000001158c1caa10000000c564244810000000f733339710000000a6e1dd12100000006c6a98541000000053718c72100000006991d7b4100000004f2cb862100000002f82966c100000001fabfb48100000009f53419e100000005f0195a0100000001fab4b80100000001faafea01000000000000000,0x20000,5⟩,
  ⟨⟨[0,0,1,1,7,7,13,7],⟨[0],[1]⟩⟩,[(16507,.vote 4 5),(13390,.vote 5 6),(17938,.vote 6 7),(948,.successor 3),(4915,.nested 4 5),(10302,.both 5 6),(15497,.both 6 7),(20502,.late 1 8)],0x1000000138cfb6a91000000121b98205100000011274aec9100000011274aec910000000f1b02718100000011a5dd31510000000f5b4b3b010000000fc7cbfc610000000dbb81d8a1000000099cd16fa1000000083d4d856100000008b27328e100000006ddbe56e1000000057e2cc441000000041ea588a1000000083a5afb5100000006ddd32d41000000036eec25b1000000036ee3f661000000015f906ea100000008ecf87fb1000000083d401e2100000004ce57ec71000000041e9c39810000000493c1dd01000000036ed54251000000020f43afb1000000015f84ab61000000041eb21c01000000015f92e2c1000000015f8c5681000000000000000,0x4000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,13,9],⟨[0],[1]⟩⟩,[(14026,.vote 4 5),(6748,.vote 5 6),(9867,.vote 6 7),(3202,.gap 1 3),(6998,.nested 4 5),(14668,.both 5 6),(17871,.nested 6 7),(26619,.late 1 8)],0x10000001574c0d6c100000012f68f24a100000011f1c33cc100000012a8fb88c10000000fa4b1f401000000193b9146a100000014f1660a2100000015966fb7a100000011e7be0de100000009c6f799810000000ae87bb86100000009c6eed70100000009c6d9074100000005ddc6740100000005ddbe04010000000c7b3361c100000009c6cd170100000004e36b1f6100000004e3602c4100000001f4908801000000113e7418610000000dcae3b8410000000ebe757fc10000000bbb84000100000005ddcbdf8100000004e36fb34100000001f49cf40100000007e7a721c100000005ddad240100000001f491f78100000001f4893501000000000000000,0x9000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,13,11],⟨[0],[1]⟩⟩,[(7985,.vote 1 2),(16802,.vote 4 5),(13916,.vote 5 6),(12213,.vote 6 7),(4872,.nested 4 5),(10212,.both 5 6),(14487,.both 6 7),(19513,.late 1 8)],0x1000000128608014100000010036960610000000f0114b1c10000000f0114b1c10000000d0b218a0100000012eebcf5110000000f7d83b8a10000000fa87693210000000d9d09fe21000000083df1ed81000000082b0c606100000007dee5967100000006ce80e94100000004cd3b4d01000000041587bea1000000082bae1d8100000006ce80c871000000036747aa5100000003673d0231000000015c849f61000000095d2eeb71000000082af780a100000004157e82410000000367355ad1000000015c7e7fe100000004157c0101000000015c818281000000015c78fc01000000000000000,0x9090000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,13,13],⟨[0],[1]⟩⟩,[(13680,.vote 4 5),(7464,.vote 5 6),(7200,.vote 6 7),(9992,.both 1 2),(6523,.nested 4 5),(13672,.both 5 6),(16657,.nested 6 7),(24811,.late 1 8)],0x1000000163e572e8100000011134baf6100000010fdb5d20100000015753432010000001094fdd8c100000016bc396b4100000010ea0c80010000001688b7888100000011153874010000000a727b6d410000000a5d335f610000000a31e519c1000000091cded1c1000000062288b4410000000577bc28810000000da70d2501000000091cd843a1000000048e6e6bc1000000048e6bd22100000001d2935c010000000f7a442a810000000aef7392010000000577bca801000000048e6e6bc100000001d295708100000009193920c10000000577b3408100000001d291c70100000001d28fb281000000000000000,0x48000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated54 : group54.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group55 : List Query := [
  ⟨⟨[0,0,1,1,7,7,13,15],⟨[0],[1]⟩⟩,[(5153,.vote 1 2),(15609,.vote 4 5),(12165,.vote 5 6),(10296,.vote 6 7),(8111,.both 1 2),(4831,.nested 4 5),(10125,.both 5 6),(14364,.both 6 7),(19347,.late 1 8)],0x100000011c9a566a10000000d396572910000000d32607fe100000010d29b73e10000000ceeb3f15100000012089c68e10000000d71578221000000117890cac10000000d7f5eb0a1000000082bf7c9b100000008193b0ee100000007cdcd864100000006bfb6e9a100000004c2c5e291000000040ca1ada10000000a0c0a4ea100000006bf9ebbd1000000035fcf6741000000035fd9b40100000001598a4f8100000008193572a1000000040c9c2061000000035fdd22e100000001598d0ea1000000040c8e46c1000000015982032100000001598a4081000000000000000,0x4848000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,13,23],⟨[0],[1]⟩⟩,[(16873,.vote 1 2),(24131,.vote 4 5),(20848,.vote 5 6),(17976,.vote 6 7),(320,.successor 3),(2933,.both 5 6),(5762,.both 6 7),(11157,.late 1 8)],0x10000000d73da28410000000b6daf26610000000ae3220a410000000ae3220a4100000009a0f0e7510000000c29f14b6100000009bdd82d6100000009e269bcc100000008a03f52210000000703e2f13100000006033ecca100000004b87bfe5100000003c4032601000000044e9943d1000000034e028fe10000000485adc9e1000000039d949df10000000281602f3100000001db2c56a1000000014cf0094100000002769ad0d1000000021c6eb0e1000000010e412cb100000000b4227d6100000000b429b621000000000000000,0x1840908000000004000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,13,31],⟨[0],[1]⟩⟩,[(18427,.vote 1 2),(23948,.vote 4 5),(21095,.vote 5 6),(14874,.vote 6 7),(3351,.both 5 6),(6243,.both 6 7),(12061,.late 1 8)],0x10000000df8ab37810000000be63512a10000000b468869810000000b4688698100000009f482f4310000000d778e9c510000000ac56bce510000000aedc54891000000098793162100000007344842d1000000069efeea810000000500404891000000041b3b13b100000004740d9171000000039c29280100000005025e8831000000040316b6e100000002c241405100000002007db57100000001672a32e100000002698051e100000000cdd4c24100000000cdd6cd61000000000000000,0x44800000020000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,13,39],⟨[0],[1]⟩⟩,[(30677,.vote 4 5),(15405,.nested 4 5),(7703,.successor 5),(19256,.late 1 7),(26959,.late 1 8)],0x100000025722de3c10000002372219221000000210e4b88c10000002047f51ec10000001d6969e8410000002005d795410000001b8bead5210000001a6616cd0100000017ac43eae100000012a6b438010000000e58db770100000017ac1f4be1000000135e49e6410000000e58ca60010000000ac297c80100000010c94acfc10000000f108f0d810000000674d01e010000000ac29c5be1000000044dd650010000000e58cfde410000000ac29c5be10000000674c17801000000044dd65001000000044dd9f981000000000000000,0x600000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,13,47],⟨[0],[1]⟩⟩,[(31113,.vote 4 5),(15308,.nested 4 5),(7654,.successor 5),(19135,.late 1 7),(26789,.late 1 8)],0x10000002535bf4f010000002338eb4a8100000020d8ef80010000002013d9e3010000001d39e8a7010000001fd22804010000001b5f7240010000001a3b7828010000001786062f0100000012d19e8c010000000e41b62c0100000019209de0c1000000133f1c55010000000ef8327b010000000ab148a10100000010ae299f010000000ef8327b01000000066a5ec7010000000ab148a1010000000446e9da010000000ab148a1010000000446e9da010000000446e9da01000000000000000,0x600000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,13,55],⟨[0],[1]⟩⟩,[(62075,.vote 4 5),(10341,.late 1 7),(21836,.late 1 8),(5748,.slope 6 7)],0x1000000192c0dbc010000001851aa4aa100000016a7ad49010000001593765901000000132dc5db01000000159376590100000012e10df68100000011fadef6010000000f487693810000000cf8722e010000000aea8ad5010000000cf8722e010000000aea8ad501000000095fdacb0100000007625971810000000ac9b0300100000008fd6828010000000564d818010000000564d8180100000003989010010000000564ee110100000003989eb601000000000000000,0x2000000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,13,63],⟨[0],[1]⟩⟩,[(59044,.vote 4 5),(9472,.late 1 7),(24147,.late 1 8),(7337,.slope 6 7)],0x10000001a4d0458010000001968c3f5e100000017abafc901000000168b2b6f010000001409e66501000000168b2b6f0100000013b9bf988100000012c94b33010000000ff7e6af810000000eafa443010000000aedcb5a010000000eafa443010000000aedcb5a010000000aedcb5a01000000072bf271010000000b45a0b4010000000964b0960100000005a2d05a0100000005a2d05a0100000003c1e03c0100000003c1d19601000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,13,77],⟨[0],[1]⟩⟩,[(14360,.vote 5 6),(742,.successor 3),(1858,.gap 4 6),(20203,.both 5 6),(19830,.late 1 5),(43007,.late 1 8)],0x10000002d837b4e51000000299322e371000000266878cd51000000266878cd510000001f77f22e410000002aacee652100000023a723172100000023fc1adb010000001d0b8d7e0100000015c5f3d8d10000001359886aa100000015c5f502f10000001355f977310000000c13f662f100000009a77d78e1000000239c6ad6610000001cf64e37d10000001213575fd1000000121358d481000000099ce15a0100000010a283ca610000000c1e7cd35100000004d8fe25e100000004d8ff5001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,13,79],⟨[0],[1]⟩⟩,[(14402,.vote 4 6),(742,.successor 3),(1861,.gap 4 6),(20192,.both 5 6),(19816,.late 1 5),(42987,.late 1 8)],0x10000002d7d45cb81000000298d732b6100000026633c508100000026633c50810000001f73a8cb810000002aa6fc0c8100000023a22cba8100000023f718a6810000001d07844f8100000015c2f703010000001353560c0100000015c30405010000001356deb7010000000c12564f0100000009a62f5d010000002643eb8c010000001cf2a19a01000000121110f1810000001211213401000000099bbc62010000000c1cdb308100000004d8512c0100000004d85e2e01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,13,95],⟨[0],[1]⟩⟩,[(11150,.vote 5 6),(1062,.successor 3),(28908,.both 5 6),(58879,.late 1 8)],0x10000003086113bc10000002cc040472100000029d3243cc100000029d3243cc1000000235d0149810000002cfb1f43c1000000266691e2e100000026e025fa610000002069fd9f610000001edb939b410000001b63c75781000000157d933401000000128a84ba6100000010fc2585c10000000d844e72810000002c1b07f981000000228836d441000000191efd17e100000013bda007010000000d29155a0100000006efb51f81000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated55 : group55.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group56 : List Query := [
  ⟨⟨[0,0,1,1,7,7,13,111],⟨[0],[1]⟩⟩,[(21679,.nested 4 5),(10840,.successor 5),(14771,.late 1 5),(52710,.late 1 8)],0x100000037616b8e41000000335425dde10000002fd6c5f3410000002fd6c5f3410000002a1d524f8100000032b37edac10000002b28d93fc10000002b28d93fc1000000256f659c010000001765a32b0100000012b7b67781000000256f44a6810000001f320c19c100000012b7a428010000000e09bb1e0100000024eb90d4810000001f321d30c10000000e09c9c4010000001765889e21000000095bd21401000000095bce6a81000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,13,127],⟨[0],[1]⟩⟩,[(33554,.vote 4 5),(7035,.successor 0),(7035,.gap 4 6),(52376,.late 1 8)],0x10000002fd5389c810000002f70968f010000002a5f5e45010000002bf1ea070100000026176cbf010000002cdcbb8d8100000027023e458100000027023e45810000002127c0fd810000001a62722f010000001572c66d810000001cbe43d2010000001769f52001000000150e237d010000000ffcec1601000000257ac153010000001ed6fe2a01000000118f77d8010000001322039a010000000bb4fa9001000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,15,1],⟨[0],[]⟩⟩,[(18289,.height 7),(15686,.vote 4 5),(11240,.vote 5 6),(27396,.vote 6 7),(364,.successor 3),(4732,.nested 4 5),(9918,.both 5 6),(12374,.nested 6 7)],0x100000013306a8e01000000126a93950100000010c23e6e8100000010c23e6e810000000e8ac60461000000119fa072010000000f46485a810000000f46485a810000000d387f20c10000000941065aa100000007eeb13641000000085f741a01000000069c41e3b10000000549bc32e100000003f758cdc1000000069c4a8ce1000000034e254671000000034e25c50100000001527582010000000beae443010000000a25f2e4810000000a25f2e4810000000897b53b610000000b0354e8010000000953379181000000095337918100000007eea918c100000004a06b13a100000003f750b0410000000468139401000000034e1c1eb100000001fb966de100000001526dc9c100000003f75fbb810000000152751cc10000000152758201000000000000000,0x600000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,15,2],⟨[0],[1]⟩⟩,[(12140,.vote 4 5),(7044,.vote 5 6),(21117,.vote 6 7),(476,.successor 3),(6184,.nested 4 5),(12962,.both 5 6),(16173,.nested 6 7),(23903,.late 1 8)],0x10000001764bd7fb100000016fb4741710000001558c4d7510000001471698bd1000000127317243100000014ccb4a7e100000012dbf8a78100000011f49d5c01000000102cc972010000000bbaf79f2100000009d1fc46010000000af1604a4100000008a3a3a1f100000006e94c5be1000000052eff48c100000008a3ac00210000000451d600110000000451c90e0100000001ba506c010000000e091124a10000000d43b6f0810000000b3b3173610000000c30284c410000000a5e214cc1000000060c322aa1000000052f17a8c100000005c26f06410000000451da93f10000000297834de100000001ba5e70c1000000052f05fa8100000001ba5ac74100000001ba506c01000000000000000,0x80000,5⟩,
  ⟨⟨[0,0,1,1,7,7,15,3],⟨[0],[1]⟩⟩,[(8246,.vote 4 5),(2763,.vote 5 6),(18493,.vote 6 7),(563,.successor 3),(7303,.nested 4 5),(15307,.both 5 6),(19098,.nested 6 7),(28227,.late 1 8)],0x10000001a3108229100000018ce57802100000017f15ab1c100000016b29f3c41000000146527e7b1000000169c17c481000000145184cdc1000000134051d6c100000011260ec3610000000d3b4861910000000aaa4e0cf10000000cec34a7810000000a33b511310000000829648171000000061f03bae10000000a33d1b6d10000000519eb25510000000519e56321000000020a5d96010000000f01724cb10000000c9ac3c3610000000d2d3d40c10000000b06f60161000000071c2f9f9100000005906415f100000006cd1be5810000000519cb1a31000000030f7a8a71000000020a488ee1000000061f16fc41000000020a5e87e1000000020a59ec81000000000000000,0x4000,5⟩,
  ⟨⟨[0,0,1,1,7,7,15,5],⟨[0],[1]⟩⟩,[(14041,.vote 4 5),(7016,.vote 5 6),(11674,.vote 6 7),(537,.successor 3),(6968,.nested 4 5),(14605,.both 5 6),(18223,.nested 6 7),(26934,.late 1 8)],0x10000001a6bd6adc1000000186dedf1e10000001718b76921000000181d6607a100000014d9a834f10000001723921e5100000013ef2d0fb100000014f3dbae3100000011ed8e61110000000d1d7884b10000000ae93cb1f10000000c54b3870100000009bc1c0e8100000007c9c0c35100000005d74c27a100000009bc16e25100000004de1498e100000004de0c098100000001f2728a010000000ef23e17410000000ca7b989910000000dbb82a1410000000bae6e992100000006d07c07f100000005d738e461000000067d5be90100000004ddfdb58100000002eba26a5100000001f26713a100000005d7395e4100000001f26abd2100000001f263e401000000000000000,0x2000,5⟩,
  ⟨⟨[0,0,1,1,7,7,15,7],⟨[0],[1]⟩⟩,[(16266,.vote 4 5),(9487,.vote 5 6),(11305,.vote 6 7),(502,.successor 3),(6520,.nested 4 5),(13666,.both 5 6),(17052,.nested 6 7),(25202,.late 1 8)],0x100000018dc0add01000000173bee004100000015fca5250100000015fca5250100000013e295dda100000016647e994100000013a1d2654100000013a1d2654100000011c13973810000000c991d8c610000000ab301f3210000000b89a6c681000000091bd6659100000007497c56a100000005771f8d41000000091bcc5821000000048de62c11000000048dddea0100000001d258c4010000000bd784c3210000000aee61924100000006606535e100000005773b69c100000006129c7a81000000048df87b9100000002bb9e6ca100000001d26e0541000000057717828100000001d25f5f4100000001d258c401000000000000000,0x4000,5⟩,
  ⟨⟨[0,0,1,1,7,7,15,9],⟨[0],[1]⟩⟩,[(14426,.vote 4 5),(6731,.vote 5 6),(10441,.vote 6 7),(3158,.nested 2 3),(6902,.nested 4 5),(14466,.both 5 6),(17624,.nested 6 7),(26252,.late 1 8)],0x1000000156175794100000013d9398d01000000129443ca0100000011b26315010000000f6d72ff210000001935826ec1000000158fe85b8100000014ae07a68100000011af1aa84100000009a46d22e10000000ac53f23a100000009a470c8a100000009a466b95100000005c912aba100000005c90d2f4100000009a459026100000004d231151100000004d235a44100000001edb2b801000000112aa72fc10000000e7be678810000000d9a05c3810000000b91f2214100000005c8f73dc100000004d227ed5100000001eda7bf4100000005c8fae38100000001eda7bf4100000001edab6501000000000000000,0x400000000,6⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated56 : group56.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group57 : List Query := [
  ⟨⟨[0,0,1,1,7,7,15,11],⟨[0],[1]⟩⟩,[(16885,.vote 4 5),(11183,.vote 5 6),(12748,.vote 6 7),(6261,.nested 4 5),(13123,.both 5 6),(15987,.nested 6 7),(23813,.late 1 8)],0x100000014f45d8dc100000013865400e1000000124b11eec1000000124b11eec10000000fea270cf10000001633787fa10000001435b27c010000001351005781000000117e0709610000000a06ce54910000000a7ecb29a100000009c8dbae8100000008bf00f21100000005e347f1b1000000053f619f6100000008bf21bb11000000045f8e9391000000045f8941e100000001bfceac010000000c569076010000000a7ecc5961000000053f5f25a1000000045f7c441100000001bfc44761000000053f7f834100000001bfd696e100000001bfd25581000000000000000,0x110000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,15,13],⟨[0],[1]⟩⟩,[(17942,.vote 4 5),(12599,.vote 5 6),(11998,.vote 6 7),(6079,.nested 4 5),(12740,.both 5 6),(15522,.nested 6 7),(23120,.late 1 8)],0x1000000145850afc100000012f4ee21c100000011c2d8bfc100000011c2d8bfc10000000f73a61e41000000158e19ef8100000012c11f2ec1000000139f2a71c100000010fbbc820100000009bc2ba1410000000a30a21b810000000980150fc1000000087dec2b8100000005b77ef4c10000000518558581000000087dc588e1000000043edbe6a1000000043ef4cda100000001b2c2d4010000000bfabdb7c10000000a30b132010000000518599f81000000043f05198100000001b2cfdd81000000051841998100000001b2b9e48100000001b2cdd081000000000000000,0x2210000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,15,15],⟨[0],[1]⟩⟩,[(19414,.vote 4 5),(15324,.vote 5 6),(11925,.vote 6 7),(5642,.nested 4 5),(11826,.both 5 6),(14408,.nested 6 7),(21461,.late 1 8)],0x100000012e29fa7010000001198bd5c21000000107c9e9801000000107c9e98010000000e57d6a32100000013cea750810000001168a641810000001168a641810000000fc3ca6d4100000009096250e100000009757dd9c100000008d179700100000007e1dbdb51000000054e7a19a100000004babd614100000007e1dfb86100000003f0f4701100000003f0e76b410000000193936e0100000009757cb54100000004bac38fc100000003f0eb4851000000019396854100000004bab92581000000019396854100000001938c1b01000000000000000,0x48440000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,15,23],⟨[0],[1]⟩⟩,[(17587,.vote 1 2),(3102,.vote 3 4),(24257,.vote 4 5),(22303,.vote 5 6),(19346,.vote 6 7),(162,.successor 3),(1489,.both 5 6),(2925,.both 6 7),(8831,.late 1 8)],0x10000000b20d8a5b100000009ff81ef01000000098f3ac8a1000000098f3ac8a100000008c299a3e10000000a11a660b100000008219b12b100000008219b12b10000000735ff2ee10000000609ee7af1000000052d205a8100000004852713f100000003ae79485100000003f4c8b4310000000317f44b0100000002e5b9cca100000002152c3e610000000201111f91000000015e3ee7210000000140125201000000011263a52100000000892b7261000000005b767cc1000000005b76aba1000000000000000,0xfc0849040000000000000003f800120006003f000000000000000000,12⟩,
  ⟨⟨[0,0,1,1,7,7,15,31],⟨[0],[1]⟩⟩,[(20088,.vote 1 2),(23313,.vote 4 5),(22644,.vote 5 6),(19158,.vote 6 7),(1544,.both 5 6),(2877,.both 6 7),(10377,.late 1 8)],0x10000000ce6b382410000000b1e4dfce10000000a94ecac410000000a94ecac41000000096f486fc10000000c2152d73100000009cf8c013100000009cf8c013100000008b333b9c10000000717033cc10000000648569ca100000005893820a10000000495cd42b100000004bebe09c100000003d15ff2610000000376e293110000000276efef210000000289c7b29100000001b940d521000000011c941d41000000005ede4821000000005ed78d01000000000000000,0x480000000000004000000000000000000,6⟩,
  ⟨⟨[0,0,1,1,7,7,15,39],⟨[0],[1]⟩⟩,[(28363,.vote 4 5),(15919,.nested 4 5),(7960,.successor 5),(19899,.late 1 7),(27859,.late 1 8)],0x1000000276529c20100000024a11670010000002228d2ed410000002228d2ed410000001e64c9b6c100000021cdb9b2e10000001c775ba8e10000001c775ba8e1000000187696f621000000134623a6010000000ed37ff30100000018767257210000001403d02ac10000000ed36edc010000000b1e9325010000000f914e098100000006ac0089010000000b1e8e91210000000472a142010000000ed3695dc10000000b1e8e912100000006abf1e3010000000472a1420100000004729d9881000000000000000,0x8000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,15,47],⟨[0],[1]⟩⟩,[(28500,.vote 4 5),(15889,.nested 4 5),(7944,.successor 5),(19861,.late 1 7),(27805,.late 1 8)],0x1000000275197fe01000000248ee0c8010000002217d512c10000002217d512c10000001e55a1194100000021bcec8d210000001c693057210000001c69305721000000186a6159e100000013885302010000000ecc1e4d010000001a14b388e100000013fa1245410000000f899829010000000b19238b010000000f897e868100000006a8a047010000000b19281ee10000000470749e010000000b19281ee10000000470749e010000000470784781000000000000000,0x8000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,15,55],⟨[0],[1]⟩⟩,[(60729,.vote 4 5),(11384,.late 1 7),(22386,.late 1 8),(5501,.slope 6 7)],0x10000001b7f3851610000001985eecd4100000017c6dadd0100000017c6dadd010000001420e4a00100000017968beb8100000013d0610d8100000013d0610d81000000100a362f810000000de8d444010000000b8e4003010000000de8d444010000000b8e4003010000000a22a9660100000007e5f4d981000000096f6b2b0100000005a9404d0100000005a9404d0100000003c62ade0100000005a9404d0100000003c62ade01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,15,63],⟨[0],[1]⟩⟩,[(59173,.vote 4 5),(11382,.late 1 7),(23424,.late 1 8),(6021,.slope 6 7)],0x10000001c572b85610000001a4e61aec10000001881969301000000188196930100000014bef96001000000184fcc3c81000000146bfd7a81000000146bfd7a8100000010882eb8810000000fc5077e010000000bd84153010000000fc5077e010000000bd84153010000000beeabd981000000080add178100000009b984e50100000005d5b6230100000005d5b6230100000003e3cec20100000003e3cec201000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated57 : group57.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
def group58 : List Query := [
  ⟨⟨[0,0,1,1,7,7,15,79],⟨[0],[1]⟩⟩,[(17500,.vote 4 6),(677,.successor 3),(6069,.gap 4 6),(18431,.both 5 6),(13717,.late 1 5),(43607,.late 1 8)],0x10000002a023f5ff1000000266a5d15710000002386d35cf10000002386d35cf10000001d32295021000000275810f681000000210361f181000000210361f1810000001afc36d8e10000001459e52b910000001223edbc210000001459e9e1310000001223f271c10000000b81b33531000000094bb1d5610000001be348829100000011b6329c7100000011b6387f8100000009bf366a010000000b0e6312f1000000046c254661000000046c29fc01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,15,95],⟨[0],[1]⟩⟩,[(19411,.vote 5 6),(964,.successor 3),(26221,.both 5 6),(53405,.late 1 8)],0x10000002c033ae65100000028972a007100000025efb8735100000025efb873510000002013598de100000028b0d0cd8100000022d477728100000022d47772810000001d666532a10000001bfd2ab1b100000018d7c7f661000000137e0d8cc100000010d12446610000000f67deb0910000000c42870a210000001f5263fcb100000016c9247ce100000011e7c9b5010000000befdbce01000000064aa7c921000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,15,111],⟨[0],[1]⟩⟩,[(21994,.nested 4 5),(10997,.successor 5),(14259,.late 1 5),(52749,.late 1 8)],0x10000003721118e81000000331b1126810000002fa3f44e810000002fa3f44e8100000029fec7b501000000327688c6810000002af96b86810000002af96b868100000025543eed010000001754abe80100000012aa23200100000025543eed010000001f1b84e38100000012aa2320010000000dff9a58010000001f1b84e3810000000dff9a58010000001754a2c041000000095511900100000009550a3d01000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,15,127],⟨[0],[1]⟩⟩,[(35171,.vote 4 5),(6864,.successor 0),(6864,.nested 4 5),(51102,.late 1 8)],0x10000002f5f5c7e010000002efd3028c10000002a0b82fc010000002b9445dc01000000260f53fe010000002bf676940100000026406c5a0100000026406c5a0100000020bb7a7c010000001a410ed20100000014ed3550010000001f6ea08601000000193dd9660100000016d828e80100000011221eae010000001b67a0fa010000000f995bce01000000130d1246010000000b6c147401000000000000000,0x0,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,1],⟨[0],[]⟩⟩,[(15415,.height 7),(12122,.vote 1 2),(13609,.vote 3 4),(36285,.vote 6 7),(5015,.both 3 4),(2508,.successor 4),(5015,.both 5 6),(10031,.nested 6 7)],0x10000000e889adcd10000000e310822510000000cca4c56410000000cca4c56410000000b6edbd6110000000b963ef8e100000008b3a89a6100000008b3a89a61000000079f3602810000000906862ef100000006045f1d11000000086caab21100000004d06324d100000006045f1d11000000039c3eb9e1000000056a44e021000000030228b0b1000000030228b0b1000000013413300100000008843aecd1000000075ff5fe41000000075ff5fe41000000069e8f1611000000062be8a0e1000000047d657261000000047d6572610000000402fc7281000000056a4c9ef100000003022f25110000000436678a1100000001ce332cd100000003022f251100000001341859e1000000030221697100000001340d5d6100000001340d5d61000000000000000,0x300000081000000000000000000000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,2],⟨[0],[1]⟩⟩,[(6039,.vote 3 4),(24550,.vote 6 7),(9197,.both 3 4),(4260,.successor 4),(9026,.wait 5 6 5),(18528,.nested 6 7),(28400,.late 1 8)],0x100000017dc9d3e6100000019697d7c3100000017805293c10000001574f3616100000014f6ad3691000000115cdf93410000000ffe4146410000000ef535b6410000000df9c5ae91000000108ce9d0f10000000b089731610000000f535b150100000008d3a27f210000000b089d6e61000000069ec16c0100000009ee19bef100000005843f22610000000584455f610000000234e160010000000e61169c310000000d925c63c10000000c2327b69100000008452c7641000000075b218e9100000009ee45b0f1000000058463c16100000007b94e8161000000034f6f0f21000000058469fe610000000234feac0100000005845111c10000000234eabb810000000234efb921000000000000000,0x8000000,5⟩,
  ⟨⟨[0,0,1,1,7,7,23,3],⟨[0],[1]⟩⟩,[(18528,.vote 6 7),(10795,.both 3 4),(5001,.successor 4),(10595,.wait 5 6 5),(21747,.nested 6 7),(33335,.late 1 8)],0x10000001c022087810000001bd9bebbb10000001ad2ac4c81000000192f7aaa6100000017be463fb100000014614851a100000012c5ba5901000000118ea274810000001067851751000000136d1d88710000000cf364bdb100000010677cc6410000000a5c4937a10000000cf35dcf7100000007c5329e810000000ba7ecbeb10000000679bc15910000000679b5275100000002971218010000000fedf717810000000e3eff231100000009b4fb050100000008a24ecf510000000ba7e740710000000679b781b100000008a2467e4100000003e29bfba10000000679b0937100000002970e6e810000000679c400e100000002971df9410000000297186de1000000000000000,0x0,5⟩]
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem validated58 : group58.all Query.check = true := by decide +kernel
set_option maxHeartbeats 128000000 in
set_option maxRecDepth 8192 in
theorem path2 : Parts.Route [0,0,1,1,7,7,11,7,0,0,0,0,0] [0,0,1,1,7,7,23,3,0,0,0,0,0] 10 .many := by
  have v := (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated4) (Vetted.join (Vetted.all validated5) (Vetted.all validated6))) (Vetted.join (Vetted.all validated7) (Vetted.join (Vetted.all validated8) (Vetted.all validated9)))) (Vetted.join (Vetted.join (Vetted.all validated10) (Vetted.join (Vetted.all validated11) (Vetted.all validated12))) (Vetted.join (Vetted.join (Vetted.all validated13) (Vetted.all validated14)) (Vetted.join (Vetted.all validated15) (Vetted.all validated16))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated17) (Vetted.join (Vetted.all validated18) (Vetted.all validated19))) (Vetted.join (Vetted.join (Vetted.all validated20) (Vetted.all validated21)) (Vetted.join (Vetted.all validated22) (Vetted.all validated23)))) (Vetted.join (Vetted.join (Vetted.all validated24) (Vetted.join (Vetted.all validated25) (Vetted.all validated26))) (Vetted.join (Vetted.join (Vetted.all validated27) (Vetted.all validated28)) (Vetted.join (Vetted.all validated29) (Vetted.all validated30)))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated31) (Vetted.join (Vetted.all validated32) (Vetted.all validated33))) (Vetted.join (Vetted.join (Vetted.all validated34) (Vetted.all validated35)) (Vetted.join (Vetted.all validated36) (Vetted.all validated37)))) (Vetted.join (Vetted.join (Vetted.all validated38) (Vetted.join (Vetted.all validated39) (Vetted.all validated40))) (Vetted.join (Vetted.join (Vetted.all validated41) (Vetted.all validated42)) (Vetted.join (Vetted.all validated43) (Vetted.all validated44))))) (Vetted.join (Vetted.join (Vetted.join (Vetted.all validated45) (Vetted.join (Vetted.all validated46) (Vetted.all validated47))) (Vetted.join (Vetted.join (Vetted.all validated48) (Vetted.all validated49)) (Vetted.join (Vetted.all validated50) (Vetted.all validated51)))) (Vetted.join (Vetted.join (Vetted.all validated52) (Vetted.join (Vetted.all validated53) (Vetted.all validated54))) (Vetted.join (Vetted.join (Vetted.all validated55) (Vetted.all validated56)) (Vetted.join (Vetted.all validated57) (Vetted.all validated58)))))))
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
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R4_H3_R1_H3_R1.H4 := by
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
